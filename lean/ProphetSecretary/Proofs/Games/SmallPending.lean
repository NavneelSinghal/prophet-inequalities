module

public import ProphetSecretary.Proofs.Games.SmallPendingCount
public import ProphetSecretary.Proofs.Games.SmallSums
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Small
open Game


/- Uniform upper bound in probability for the price of a small trial.
After fixing the finite prefix, its remaining contribution is controlled
by the probability that a label from the prefix is still pending. -/

variable {F G : Game} {b u s ε : ℝ}

private theorem estimate (h : G.Extremal) (hm : Means G)
    (hc : G.lowChange b u F) (hb : 0 < b) (hs : s ∈ Ioc (0:ℝ) 1) (he : 0 < ε)
    (j m : ℕ) :
    ε * prob F.sample (fun w => s*(G.K₀+ε) < F.W j (1-s) w) ≤
      (m:ℝ)*(s*ε) + (labels G m + u) := by
  obtain ⟨hf,hu,_⟩ := sums h hm hc hb
  have hK : F.K₀ ≤ G.K₀ := by
    rw [K₀,K₀,hc.2.2.1]
    exact add_le_add le_rfl (integral_mono_measure hc.2.2.2.2.1
      (h.1.1.choose_spec.2.2.2.1.mono fun _ hy => hy.1) hm.2)
  let p (i : ℕ) := if i < m then s*ε else 0
  let q (i : F.active) := ∫ x, missing m i x ∂F.law i
  have hp0 (i : ℕ) : 0 ≤ p i := by
    unfold p
    split
    · exact (mul_pos hs.1 he).le
    · exact le_rfl
  have hp' : ∀ i ∉ Finset.range m, p i = 0 :=
    fun _ hi => ite_eq_right (fun h => hi (Finset.mem_range.mpr h))
  have hp : Summable p := summable_of_ne_finset_zero hp'
  have hq : Summable q := missing_summable hc.1 hf m
  have hq0 : ∀ i, 0 ≤ q i := missing_int_nonneg hc.1 m
  have ha : Summable (fun i : F.active => p i + q i) := (hp.subtype _).add hq
  have ht : (∑' i : F.active, p i) ≤ (m:ℝ)*(s*ε) := by
    refine (hp.tsum_subtype_le p F.active hp0).trans_eq ?_
    rw [tsum_eq_sum hp',Finset.sum_congr rfl
      (g:=fun _ => s*ε) (fun i hi => ite_eq_left (Finset.mem_range.mp hi)),
      Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hl (i : F.active) (hi : i.val < m) : s*ε ≤ p i + q i := by
    rw [show p i = s*ε from ite_eq_left hi]
    exact le_add_of_nonneg_right (hq0 _)
  have hr (i : F.active) (hi : m ≤ i.val) : (∫ y, y ∂F.law i) ≤ p i + q i := by
    simp [q,p,missing,hi.not_gt]
  refine (high_prob hc.1 hf hK hs he j m
    (fun i => add_nonneg (hp0 _) (hq0 i)) ha hl hr).trans ?_
  have hpt : Summable (fun i : F.active => p i) := hp.subtype _
  rw [hpt.tsum_add hq]
  exact add_le_add ht (hu m)

theorem high (h : G.Extremal) (hm : Means G) {ω : ℝ → ℝ}
    (hω : Tendsto ω (𝓝[>] 0) (𝓝 0)) {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ F, G.lowChange b (ω b) F →
      ∀ j : ℕ, ∀ s ∈ Ioc (0:ℝ) (b/G.J),
        prob F.sample (fun w => s*(G.K₀+ε) < F.W j (1-s) w) ≤ δ := by
  obtain ⟨m,hm'⟩ := ((sums_limit h hm).1.eventually
    (eventually_lt_nhds (mul_pos he hd))).exists
  have ht : Tendsto (fun b => (m:ℝ)*(b/G.J*ε) + (labels G m+ω b))
      (𝓝[>] 0) (𝓝 (labels G m)) := by
    have hu : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (((hu.div_const G.J).mul_const ε).const_mul (m:ℝ)).add (hω.const_add (labels G m))
  filter_upwards [Ioo_mem_nhdsGT h.2.1,ht.eventually (eventually_lt_nhds hm')]
    with b hb hsmall F hc j s hs
  have hs' : s ∈ Ioc (0:ℝ) 1 := ⟨hs.1,hs.2.trans ((div_le_one h.2.1).mpr hb.2.le)⟩
  apply le_of_mul_le_mul_left _ he
  exact (estimate h hm hc hb.1 hs' he j m).trans
    ((add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs.2 he.le)
      (Nat.cast_nonneg _)) le_rfl).trans hsmall.le)

end Sharp.PS.Small
