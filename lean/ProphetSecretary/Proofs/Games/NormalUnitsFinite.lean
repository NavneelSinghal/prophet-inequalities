module

public import ProphetSecretary.Proofs.Games.NormalUnits
public import ProphetSecretary.Proofs.Games.FlowDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Continuation values after rescaling and exchanging two label indices. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Normalize
open Game Flow

/-- If the values agree after every label deletion, multiplying their
difference D by t^n cancels the n label arrival terms. The remaining
stream term Q has the opposite sign from D, so the square cannot increase. -/
private theorem unique {D Q : ℝ → ℝ} {n : ℕ} (hc : ContinuousOn D (Icc 0 1))
    (h0 : n = 0 → D 0 = 0)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt D (Q t - (n:ℝ)*(D t/t)) t)
    (hq : ∀ t ∈ Ioo (0:ℝ) 1, D t * Q t ≤ 0) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) :
    D s = 0 := by
  let f (t : ℝ) := t^n*D t
  have hf : ContinuousOn f (Icc (0:ℝ) 1) := (continuousOn_id.pow _).mul hc
  have hf0 : f 0 = 0 := by
    by_cases hn : n = 0
    · simp [f,h0 hn]
    · simp [f,hn]
  have hdf (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt f (t^n*Q t) t := by
    refine (((hasDerivAt_id' t).fun_pow n).fun_mul (hd t ht)).congr_deriv ?_
    have ht0 := ht.1
    by_cases hn : n = 0
    · simp [hn]
    rw [← pow_sub_one_mul hn t]
    field_simp
    ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun t => (f t)^2)
    (fun t => 2 * f t * (t^n*Q t)) hs.1
    ((hf.pow 2).mono (Icc_subset_Icc_right hs.2))
    (fun t ht => by simpa using
      (hdf t ⟨ht.1,ht.2.trans_le hs.2⟩).fun_pow 2)
  have hn : 2 * f t * (t^n*Q t) ≤ 0 := by
    rw [show 2 * f t * (t^n*Q t) = 2 * (t^n)^2 * (D t * Q t) by unfold f; ring]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two (sq_nonneg _))
      (hq t ⟨ht.1,ht.2.trans_le hs.2⟩)
  rw [he,hf0,zero_pow (by decide : 2 ≠ 0),sub_zero,sub_zero,
    div_le_iff₀ hs.1,zero_mul] at hn
  exact (mul_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hn (sq_nonneg _)))).resolve_left
    (pow_ne_zero n hs.1.ne')

private theorem scaled_gain {k : ℝ} (hk : 0 < k) (μ : Law) (x : ℝ) :
    gain (μ.map (fun y => k*y)) (k*x) = k*gain μ x := by
  have hm : Measurable (fun y : ℝ => pos (y-k*x)) :=
    (measurable_id.sub measurable_const).max measurable_const
  rw [gain,gain,integral_map (show Measurable (fun y : ℝ => k*y) from measurable_const.mul measurable_id).aemeasurable
    hm.aestronglyMeasurable,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y => by
    simp only [pos,mul_max_of_nonneg _ _ hk.le,mul_zero,mul_sub])

private theorem gain_decreasing {μ : Law} [IsFiniteMeasure μ] (hi : Integrable id μ) :
    Antitone (gain μ) := by
  have hp (v : ℝ) : Integrable (fun x => pos (x-v)) μ :=
    (hi.sub (integrable_const v)).sup (integrable_const (0:ℝ))
  exact fun a b hab => integral_mono (hp _) (hp _)
    (fun x => max_le_max (sub_le_sub_left hab x) le_rfl)

private theorem at_zero {G : Game} (hb : G.bonus = 0) : continuation G ∅ 0 = 0 := by
  let R := G.subset ∅ 0
  have hr : R.bounded 0 := by simp [R,Game.subset,bounded,intensity]
  have hl := wait_le_V hr
  have hu := Game.V_upper hr
  rw [continuation,Finset.coe_empty]
  change R.V = 0
  have hj : R.J = 0 := zero_mul _
  have hb' : R.bonus = 0 := hb
  rw [hb',hj,add_zero] at hl
  rw [hb',hj,abs_zero,add_zero,add_zero] at hu
  exact le_antisymm hu hl

private theorem income_diff {G : Game} {i : ℕ} {k : ℝ} (hk : 0 < k)
    (S : Finset ℕ) (s : ℝ)
    (ih : ∀ j ∈ S, continuation (units G i k) (S.erase j) s =
      k * continuation G ((S.erase j).map (Equiv.swap 0 i).toEmbedding) s) :
    let F := units G i k
    let T := S.map (Equiv.swap 0 i).toEmbedding
    income F S s - k * income G T s =
      (gain F.ν (continuation F S s) - gain F.ν (k*continuation G T s))
        - (S.card:ℝ) * ((continuation F S s - k*continuation G T s)/s) := by
  intro F T
  have he (j : ℕ) (hj : j ∈ S) :
      (gain (F.law j) (continuation F (S.erase j) s) +
        continuation F (S.erase j) s - continuation F S s) / s =
      k * ((gain (G.law ((Equiv.swap 0 i).toEmbedding j))
        (continuation G (T.erase ((Equiv.swap 0 i).toEmbedding j)) s) +
        continuation G (T.erase ((Equiv.swap 0 i).toEmbedding j)) s - continuation G T s) / s)
        - (continuation F S s - k*continuation G T s)/s := by
    have hh : F.law j = (G.law ((Equiv.swap 0 i).toEmbedding j)).map (fun x => k*x) := rfl
    have ha := ih j hj
    rw [Finset.map_erase] at ha
    change continuation F (S.erase j) s = k*continuation G
      (T.erase ((Equiv.swap 0 i).toEmbedding j)) s at ha
    rw [ha,hh,scaled_gain hk]
    ring
  have hv : gain F.ν (k*continuation G T s) = k*gain G.ν (continuation G T s) :=
    scaled_gain hk _ _
  rw [income,income,Finset.sum_congr rfl he,Finset.sum_sub_distrib,Finset.sum_const,
    nsmul_eq_mul,← Finset.mul_sum,hv,show F.J = k*G.J from rfl]
  unfold T
  rw [Finset.sum_map]
  ring

theorem units_continuation {G : Game} {i : ℕ} {B k : ℝ}
    (h : regular G B) (hf : regular (units G i k) (k*B)) (hk : 0 < k)
    (S : Finset ℕ) (hS : (S : Set ℕ) ⊆ (units G i k).active) (s : ℝ)
    (hs : s ∈ Ioc (0:ℝ) 1) :
    continuation (units G i k) S s = k * continuation G (S.map (Equiv.swap 0 i).toEmbedding) s := by
  induction S using Finset.strongInductionOn generalizing s with
  | _ S ih =>
    let F := units G i k
    let T := S.map (Equiv.swap 0 i).toEmbedding
    have hT : (T : Set ℕ) ⊆ G.active := by
      intro j hj
      obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp hj
      exact hS hl
    let D (t : ℝ) := continuation F S t - k * continuation G T t
    let Q (t : ℝ) := gain F.ν (continuation F S t) - gain F.ν (k * continuation G T t)
    have hc : ContinuousOn D (Icc 0 1) :=
      (Cut.continuous_v hf.1 hf.2.1 S).sub
        (continuousOn_const.mul (Cut.continuous_v h.1 h.2.1 T))
    apply sub_eq_zero.mp
    refine unique (D:=D) (n:=S.card) (Q:=Q) hc ?_ ?_ ?_ hs
    · intro hn
      have he := Finset.card_eq_zero.mp hn
      simp only [D,T,F,he,Finset.map_empty,at_zero hf.2.1,at_zero h.2.1,mul_zero,sub_zero]
    · intro t ht
      have hd := (hasDerivAt_income hf hS (first_equation _ _ hf _ hS) ht).fun_sub
        ((hasDerivAt_income h hT (first_equation _ _ h _ hT) ht).const_mul k)
      refine hd.congr_deriv (income_diff hk S t ?_)
      intro j hj
      exact ih _ (Finset.erase_ssubset hj)
        (fun _ hl => hS (Finset.mem_of_mem_erase hl)) t (Ioo_subset_Ioc_self ht)
    · intro t _
      have : IsFiniteMeasure F.ν := ⟨hf.2.2.2.1⟩
      have ha : Antitone (gain F.ν) := gain_decreasing (stream_integrable hf)
      rcases le_total (continuation F S t) (k*continuation G T t) with hp|hp
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) (sub_nonneg.mpr (ha hp))
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp) (sub_nonpos.mpr (ha hp))

end Sharp.PS.Normalize
