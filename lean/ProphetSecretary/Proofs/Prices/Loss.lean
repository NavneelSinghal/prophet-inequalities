module

public import ProphetSecretary.Proofs.Prices.Ranges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Prices

/-! ran-num.tex, the endpoint bound on the loss from large offers. -/

namespace Data
variable {u : Data}

def tailLoss (e : ℝ) := pos (1/2-e)^2-2/3*pos (1/2-e)^3

theorem tailLoss_zero : tailLoss 0 = 1/6 := by norm_num [tailLoss,pos]
theorem tailLoss_left {e : ℝ} (he : e ≤ 1/2) :
    tailLoss e = 1/6-e/2+2/3*e^3 := by
  unfold tailLoss pos
  rw [max_eq_left (sub_nonneg.mpr he)]
  ring
theorem tailLoss_right {e : ℝ} (he : 1/2 ≤ e) : tailLoss e = 0 := by
  unfold tailLoss pos
  rw [max_eq_right (sub_nonpos.mpr he)]
  norm_num

theorem tailLoss_nonneg {e : ℝ} (he : 0 ≤ e) : 0 ≤ tailLoss e := by
  have hp : pos (1/2-e) ≤ 1/2 := max_le (by linarith) (by norm_num)
  unfold tailLoss
  linarith only [mul_nonneg (sq_nonneg (pos (1/2-e))) (sub_nonneg.mpr hp),
    sq_nonneg (pos (1/2-e))]

/-- Secants from zero have increasing slope, including when the right
endpoint passes the point where the positive part becomes zero. -/
theorem tailLoss_secant {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    y*(tailLoss x-tailLoss 0) ≤ x*(tailLoss y-tailLoss 0) := by
  have hy := hx.trans hxy
  rw [tailLoss_zero]
  rcases le_total y (1/2) with h | h
  · rw [tailLoss_left (hxy.trans h),tailLoss_left h]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy 2) (mul_nonneg hx hy)]
  rw [tailLoss_right h]
  rcases le_total x (1/2) with hx' | hx'
  · rw [tailLoss_left hx']
    have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hx' 2) (mul_nonneg hx hy)
    linarith only [h₁, mul_le_mul_of_nonneg_left h hx]
  rw [tailLoss_right hx']
  linarith

theorem loss_secant (h : u.ranges) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    u.loss x ≤ max (u.loss 0) (u.loss y) := by
  rcases (hx.trans hxy).eq_or_lt with he | hy
  · rw [le_antisymm (hxy.trans he.ge) hx]
    exact le_max_left _ _
  have hz : 0 < 1-u.z := by linarith [h.z_lt_w,h.w_lt]
  have hl : y*(u.loss x-u.loss 0) ≤ x*(u.loss y-u.loss 0) := by
    change y*(u.g*x+tailLoss x/(1-u.z)-(u.g*0+tailLoss 0/(1-u.z))) ≤
      x*(u.g*y+tailLoss y/(1-u.z)-(u.g*0+tailLoss 0/(1-u.z)))
    field_simp
    linarith only [tailLoss_secant hx hxy]
  rcases le_total (u.loss y) (u.loss 0) with h₁ | h₁
  · refine le_trans ?_ (le_max_left _ _)
    apply le_of_mul_le_mul_left _ hy
    linarith only [hl,mul_le_mul_of_nonneg_left h₁ hx]
  refine le_trans ?_ (le_max_right _ _)
  apply le_of_mul_le_mul_left _ hy
  linarith only [hl,mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr h₁)]

theorem loss_upper {e Z : ℝ} (h : u.ranges) (he : 0 ≤ e) (hZ : Z ∈ Ico u.z 1) :
    u.loss e ≤ high*e+tailLoss e/(1-Z) := by
  exact add_le_add (mul_le_mul_of_nonneg_right h.2.1.2 he)
    (div_le_div_of_nonneg_left (tailLoss_nonneg he) (sub_pos.mpr hZ.2) (sub_le_sub_left hZ.1 1))

theorem loss_endpoints {E Z : ℝ} (h : u.ranges) (hE : u.V-u.b ≤ E) (hZ : Z ∈ Ico u.z 1) :
    max (u.loss 0) (u.loss (u.V-u.b)) ≤
      max (1/(6*(1-Z))) (high*E+tailLoss E/(1-Z)) := by
  have he := sub_nonneg.mpr h.bV
  have hz := loss_upper h (le_refl 0) hZ
  rw [tailLoss_zero, mul_zero, zero_add, div_div] at hz
  have hmax := max_le_max hz (loss_upper h (he.trans hE) hZ)
  exact (max_le (le_max_left _ _) (loss_secant h he hE)).trans hmax

end Data
end Sharp.Prices
