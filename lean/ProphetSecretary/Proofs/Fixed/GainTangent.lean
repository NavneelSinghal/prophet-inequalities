module

public import ProphetSecretary.Proofs.Fixed.GainMarginal
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The two estimates on the sum of the tangent coefficients,
fix.tex:619–636. The first uses the chord of the convex function φ
on [0, λ]. The second uses the tangent bound on 1-exp(-x). -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Fixed.Gain
open Loss Reduction

def φ (a x : ℝ) := exp x - 1 + (1/a-1)*(1-exp (-x))

theorem φ_convex {a : ℝ} (ha : 1/2 ≤ a) : ConvexOn ℝ (Ici 0) (φ a) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici _)
    (f' := fun x => exp x + (1/a-1)*exp (-x))
    (f'' := fun x => exp x - (1/a-1)*exp (-x))
  · unfold φ
    fun_prop
  · intro x _
    apply HasDerivAt.hasDerivWithinAt
    unfold φ
    convert ((Real.hasDerivAt_exp x).sub_const 1).add
      (((hasDerivAt_id' x).neg.exp.const_sub 1).const_mul (1/a-1)) using 1
    simp only [Pi.neg_apply]
    ring
  · intro x _
    apply HasDerivAt.hasDerivWithinAt
    convert (Real.hasDerivAt_exp x).add
      ((hasDerivAt_id' x).neg.exp.const_mul (1/a-1)) using 1
    simp only [Pi.neg_apply]
    ring
  · intro x hx
    have hx' : 0 ≤ x := interior_subset hx
    have h : 1/a - 1 ≤ 1 := by
      rw [sub_le_iff_le_add, div_le_iff₀ (by linarith : 0 < a)]
      linarith
    apply sub_nonneg.mpr
    exact (mul_le_of_le_one_left (exp_pos _).le h).trans (exp_le_exp.mpr (by linarith))

variable {F : Reduction} {i : ℕ}

theorem rate_sum (h : F.base) :
    (∑ i ∈ (finite h).toFinset, F.E.kᵢ i) = F.l := by
  unfold Reduction.l Normal.rate Normal.kᵢ
  rw [q_prod h, Real.log_prod, Finset.sum_neg_distrib]
  exact fun _ hi => (sub_pos.mpr (success_mem h ((finite h).mem_toFinset.mp hi)).2).ne'

theorem φ_eq (h : F.base) (hi : i ∈ F.labels) :
    φ F.a (F.E.kᵢ i) = (1/F.a+F.E.odds i)*F.E.pᵢ i := by
  have hp := sub_pos.mpr (success_mem h hi).2
  unfold φ Normal.kᵢ Normal.odds
  rw [exp_neg, neg_neg, exp_log hp]
  field_simp
  ring

theorem φ_sum (h : F.base) (ha : 1/2 ≤ F.a) :
    (∑ i ∈ (finite h).toFinset, φ F.a (F.E.kᵢ i)) ≤ φ F.a F.l := by
  have hl := l_pos h
  have hk : ∀ i ∈ (finite h).toFinset, 0 < F.E.kᵢ i :=
    fun _ hi => rate_pos h ((finite h).mem_toFinset.mp hi)
  calc
    _ ≤ ∑ i ∈ (finite h).toFinset, φ F.a F.l / F.l * F.E.kᵢ i := by
      apply Finset.sum_le_sum
      intro i hi
      have hle := (Finset.single_le_sum (fun j hj => (hk j hj).le) hi).trans_eq (rate_sum h)
      have hh := (φ_convex ha).secant_mono (mem_Ici.mpr (le_refl 0))
        (mem_Ici.mpr (hk i hi).le) (mem_Ici.mpr hl.le) (hk i hi).ne' hl.ne' hle
      rw [show φ F.a 0 = 0 by simp [φ], sub_zero, sub_zero, sub_zero, sub_zero] at hh
      exact (div_le_iff₀ (hk i hi)).mp hh
    _ = _ := by rw [← Finset.mul_sum, rate_sum h, div_mul_cancel₀ _ hl.ne']

theorem tangent_sum (h : F.base) :
    exp F.l * (∑ i ∈ (finite h).toFinset, (1/F.a+F.E.odds i)*F.E.pᵢ i) ≤
      if 1/2 ≤ F.a then (1/F.a+odds F.l)*odds F.l
      else exp F.l*(F.l/F.a+odds F.l-F.l) := by
  have hφ : (∑ i ∈ (finite h).toFinset, (1/F.a+F.E.odds i)*F.E.pᵢ i) =
      ∑ i ∈ (finite h).toFinset, φ F.a (F.E.kᵢ i) :=
    Finset.sum_congr rfl fun _ hi => (φ_eq h ((finite h).mem_toFinset.mp hi)).symm
  rw [hφ]
  split
  next ha =>
    refine (mul_le_mul_of_nonneg_left (φ_sum h ha) (exp_pos _).le).trans_eq ?_
    unfold φ odds
    rw [exp_neg]
    have hl := exp_pos F.l
    field_simp
    ring
  next =>
    have hα := a_mem h
    have hh : 0 ≤ 1/F.a - 1 := sub_nonneg.mpr
      ((le_div_iff₀ hα.1).mpr (by linarith [hα.2]))
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    calc
      _ ≤ ∑ i ∈ (finite h).toFinset, (F.E.odds i+(1/F.a-1)*F.E.kᵢ i) := by
        apply Finset.sum_le_sum
        intro i hi
        unfold φ
        rw [← odds_eq h ((finite h).mem_toFinset.mp hi)]
        exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
          (by linarith only [add_one_le_exp (-F.E.kᵢ i)]) hh)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, rate_sum h]
        exact (add_le_add_left (odds_sum h) _).trans_eq (by ring)

end Sharp.Fixed.Gain
