module

public import ProphetSecretary.Proofs.Prices.MovementDuration
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Quadratic lower bounds on the two factors in the displacement
denominator above the minimum positive offer, ran.tex:713–729. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Prices.Density

private theorem cosh_lower {y : ℝ} (hy : 0 ≤ y) : 1+y^2/2 ≤ cosh y := by
  have he := (Real.hasSum_cosh y).summable.sum_le_tsum (Finset.range 2)
    (fun i _ => by positivity)
  rw [(Real.hasSum_cosh y).tsum_eq] at he
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  exact he

private theorem sinh_lower {y : ℝ} (hy : 0 ≤ y) : y+y^3/6 ≤ sinh y := by
  have he := (Real.hasSum_sinh y).summable.sum_le_tsum (Finset.range 2)
    (fun i _ => by positivity)
  rw [(Real.hasSum_sinh y).tsum_eq] at he
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  exact he

private theorem duration_lower {y : ℝ} (hy : 0 ≤ y) :
    exp (-y/2)*(1+y^2/24) ≤ T₀ y := by
  rcases hy.eq_or_lt with he|hy
  · subst y
    simp [T₀]
  have hid : T₀ y * (y/2) = exp (-y/2) * sinh (y/2) := by
    rw [T₀,intervalIntegral.integral_comp_mul_left exp (neg_ne_zero.mpr hy.ne'),
      integral_exp,mul_one,mul_zero,exp_zero,smul_eq_mul,Real.sinh_eq,← mul_div_assoc (exp (-y/2)),
      mul_sub (exp (-y/2)),← exp_add,← exp_add,show -y/2+y/2=0 by ring,show -y/2+ -(y/2) = -y by ring,
      exp_zero]
    field_simp
    ring
  apply le_of_mul_le_mul_right _ (half_pos hy)
  rw [hid,mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_trans (by exact le_of_eq (by ring))
    (sinh_lower (half_pos hy).le)) (exp_pos _).le

theorem denominator {p k l : ℝ} (hp : p < 1) (hk : k = -log (1-p))
    (hk₀ : 0 ≤ k) (hkl : k ≤ l) :
    exp (-l/2)*(1+l^2/32) ≤ (1-p/2)*T₀ (l-k) := by
  have hp' : 1-p/2 = exp (-k/2)*cosh (k/2) := by
    rw [Real.cosh_eq,← mul_div_assoc,mul_add,← exp_add,← exp_add,
      show -k/2+k/2=0 by ring,show -k/2+ -(k/2)=log (1-p) by rw [hk]; ring,
      exp_zero,exp_log (sub_pos.mpr hp)]
    ring
  have hu : 1+l^2/32 ≤ (1+(k/2)^2/2)*(1+(l-k)^2/24) := by
    nlinarith only [sq_nonneg (4*k-l),sq_nonneg (k*(l-k))]
  have hh : exp (-l/2) = exp (-k/2) * exp (-(l-k)/2) := by
    rw [← exp_add]
    congr 1
    ring
  refine (mul_le_mul_of_nonneg_left hu (exp_pos _).le).trans ?_
  rw [hh,mul_mul_mul_comm]
  exact mul_le_mul ((mul_le_mul_of_nonneg_left (cosh_lower (div_nonneg hk₀ zero_le_two))
    (exp_pos _).le).trans_eq hp'.symm) (duration_lower (sub_nonneg.mpr hkl))
    (by positivity) (by linarith)

end Sharp.Prices.Density
