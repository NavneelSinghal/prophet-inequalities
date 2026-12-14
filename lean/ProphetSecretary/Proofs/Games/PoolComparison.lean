module

public import ProphetSecretary.Proofs.Games.PoolOne
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Continuity estimate for the finite games obtained after pooling.
At a pending label the error in the reward from rejection comes from
the smaller pending set. The label's own gain costs at most one more ε.
The running reward and the stream together cost at most 2ε per unit time. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.PS.Pool
open Flow Game

variable {G F : Game} {A B ε t : ℝ} {S : Finset ℕ}

private theorem decreasing_gain {μ : Law} [IsFiniteMeasure μ] (hi : Integrable id μ) :
    Antitone (gain μ) := by
  have hp (v : ℝ) : Integrable (fun x => pos (x-v)) μ :=
    (hi.sub (integrable_const v)).sup (integrable_const (0:ℝ))
  exact fun _ _ hab => integral_mono (hp _) (hp _)
    (fun x => max_le_max (sub_le_sub_left hab x) le_rfl)

private theorem nonneg_value (h : regular G B) (S : Finset ℕ) (ht : t ∈ Ioo (0:ℝ) 1) :
    0 ≤ continuation G S t := by
  have hr := regular_subset h S (Ioo_subset_Ioc_self ht)
  have hw := wait_le_V hr.1
  rw [hr.2.1,add_zero] at hw
  exact hr.2.2.1.le.trans hw

private theorem empty_value (h : regular G B) : continuation G ∅ 0 = 0 := by
  let R := G.subset ∅ 0
  have hr : R.bounded 0 := by simp [R,Game.subset,bounded,intensity]
  have hl := wait_le_V hr
  have hu := Game.V_upper hr
  rw [continuation,Finset.coe_empty]
  change R.V = 0
  have hj : R.J = 0 := zero_mul _
  have hb : R.bonus = 0 := h.2.1
  rw [hb,hj,add_zero] at hl
  rw [hb,hj,abs_zero,add_zero,add_zero] at hu
  exact le_antisymm hu hl

private theorem label_shift {μ ν : Law} (ho : Offer μ)
    (hl : ∀ v ≥ 0, gain μ v ≤ gain ν v + ε)
    {u v δ : ℝ} (hv : 0 ≤ v) (hd : 0 ≤ δ) (hu : u ≤ v + δ) :
    gain μ u + u ≤ gain ν v + v + (δ+ε) := by
  have := ho.1
  have hm : gain μ u + u ≤ gain μ (v+δ) + (v+δ) := by
    simpa using label_convex ho (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
      (u := u) (v := v+δ) (w := 0) (by simpa using hu)
  have ha := decreasing_gain ho.2.2 (le_add_of_nonneg_right hd : v ≤ v+δ)
  linarith only [hm,ha,hl v hv]

private def excess (G F : Game) (S : Finset ℕ) (ε t : ℝ) :=
  continuation G S t - (continuation F S t + (S.card + 2*t)*ε)

private def arrival (G : Game) (S : Finset ℕ) (t : ℝ) (i : ℕ) :=
  (gain (G.law i) (continuation G (S.erase i) t) +
    continuation G (S.erase i) t - continuation G S t) / t

private theorem comparison_rate (h : regular G B) (hf : regular F A) (he : 0 < ε)
    (hj : G.J ≤ F.J + ε) (hs : ∀ v ≥ 0, gain G.ν v ≤ gain F.ν v + ε)
    (hl : ∀ i ∈ S, ∀ v ≥ 0, gain (G.law i) v ≤ gain (F.law i) v + ε)
    (hg : (S : Set ℕ) ⊆ G.active) (ht : t ∈ Ioo (0:ℝ) 1)
    (hd : 0 ≤ excess G F S ε t)
    (ih : ∀ i ∈ S, continuation G (S.erase i) t ≤
      continuation F (S.erase i) t + ((S.erase i).card + 2*t)*ε) :
    income G S t - (income F S t + 2*ε) ≤ -((S.card:ℝ)*(excess G F S ε t/t)) := by
  have ht' := ht.1
  have hv : continuation F S t ≤ continuation G S t :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ (S.card + 2*t)*ε)).trans (sub_nonneg.mp hd)
  have : IsFiniteMeasure G.ν := ⟨h.2.2.2.1⟩
  have hstream := (decreasing_gain (stream_integrable h) hv).trans (hs _ (nonneg_value hf S ht))
  have ha (i : ℕ) (hi : i ∈ S) :
      arrival G S t i ≤ arrival F S t i - excess G F S ε t/t := by
    have hi' := label_shift (h.1.2.2.1 i (hg hi)).1 (hl i hi)
      (nonneg_value hf (S.erase i) ht) (by positivity : 0 ≤ ((S.erase i).card + 2*t)*ε) (ih i hi)
    have hc : ((S.erase i).card:ℝ) + 1 = S.card := by
      exact_mod_cast Finset.card_erase_add_one hi
    rw [arrival,arrival,← sub_div]
    apply div_le_div_of_nonneg_right _ ht.1.le
    unfold excess
    rw [← hc]
    linarith only [hi']
  have ha' := Finset.sum_le_sum ha
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at ha'
  change G.J + gain G.ν (continuation G S t) + ∑ i ∈ S, arrival G S t i -
    (F.J + gain F.ν (continuation F S t) + (∑ i ∈ S, arrival F S t i) + 2*ε) ≤ _
  linarith only [hj,hstream,ha']

/-- A common error bound on the running reward and the gains of each
source controls the continuation values of the two finite games. -/
theorem compare_continuation (h : regular G B) (hf : regular F A) (he : 0 < ε)
    (hj : G.J ≤ F.J + ε) (hs : ∀ v ≥ 0, gain G.ν v ≤ gain F.ν v + ε)
    (hl : ∀ i ∈ S, ∀ v ≥ 0, gain (G.law i) v ≤ gain (F.law i) v + ε)
    (hg : (S : Set ℕ) ⊆ G.active) (ht : (S : Set ℕ) ⊆ F.active)
    (s : ℝ) (hst : s ∈ Ioc (0:ℝ) 1) :
    continuation G S s ≤ continuation F S s + (S.card + 2*s)*ε := by
  induction S using Finset.strongInductionOn generalizing s with
  | _ S ih =>
    have hc : ContinuousOn (excess G F S ε) (Icc 0 1) :=
      (Cut.continuous_v h.1 h.2.1 S).sub ((Cut.continuous_v hf.1 hf.2.1 S).add
        ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).mul continuousOn_const))
    apply sub_nonpos.mp
    refine Pool.compare (n := S.card) (d := fun t => income G S t - (income F S t + 2*ε))
      hc ?_ ?_ ?_ hst
    · intro hn
      simp [excess,Finset.card_eq_zero.mp hn,empty_value h,empty_value hf]
    · intro t htime
      have ha := hasDerivAt_income h hg (first_equation _ _ h _ hg) htime
      have hb := hasDerivAt_income hf ht (first_equation _ _ hf _ ht) htime
      refine (ha.fun_sub (hb.fun_add ((((hasDerivAt_id' t).const_mul 2).const_add
        (S.card:ℝ)).mul_const ε))).congr_deriv ?_
      ring
    · intro t htime hd
      refine comparison_rate h hf he hj hs hl hg htime hd fun i hi => ?_
      exact ih _ (Finset.erase_ssubset hi)
        (fun j hj => hl j (Finset.mem_of_mem_erase hj))
        (fun _ hj => hg (Finset.mem_of_mem_erase hj))
        (fun _ hj => ht (Finset.mem_of_mem_erase hj)) t (Ioo_subset_Ioc_self htime)

end Sharp.PS.Pool
