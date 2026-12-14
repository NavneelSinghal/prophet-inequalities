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

/-! ran-num.tex, the tangent test for (ran:31). -/

namespace Data
variable {u : Data}

/-- Multiplying the tangent inequality by the positive square root
at x leaves a two-dimensional Cauchy-Schwarz inequality. -/
theorem moment_tangent {x y k : ℝ} (hk : 0 ≤ k) :
    sqrt (1+k*x^2) + k*x/sqrt (1+k*x^2)*(y-x) ≤ sqrt (1+k*y^2) := by
  have hx : 0 < 1+k*x^2 := by positivity
  have hy : 0 < 1+k*y^2 := by positivity
  have hs := Real.sqrt_pos.mpr hx
  have h : 1+k*x*y ≤ sqrt (1+k*y^2)*sqrt (1+k*x^2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hy.le, Real.sq_sqrt hx.le]
    linarith only [mul_nonneg hk (sq_nonneg (x-y))]
  apply le_of_mul_le_mul_right _ hs
  rw [add_mul, mul_right_comm (k*x / _), div_mul_cancel₀ _ hs.ne', ← sq,
    Real.sq_sqrt hx.le]
  linarith only [h]

/-- Endpoints q, r, B, D refer to q₋, r₋, b₊, and the upper bound
on the mean distinguished offer. The loss term is rounded separately. -/
theorem moment_test (h : u.ranges) (hs : u.scalars) {q r B D loss l : ℝ}
    (hq : q ∈ Icc 0 u.q) (hr : r ∈ Icc 0 u.r) (hB : u.b ≤ B) (hD : u.db ≤ D)
    (hloss : loss ≤ (1-u.θ)*u.I/u.g)
    (hl : l ≤ (0.72/0.28)*(q+r)/sqrt (1+(0.72/0.28)*(q+r)^2)) :
    sqrt (1+(0.72/0.28)*(q+r)^2)-1 ≤
      q*D+r*B-loss+pos (B-l)*(1-(q+r)) := by
  have hr₀ := hr.1
  have hq₀ := hq.1
  have hcr : (0.72:ℝ)/0.28 ≤ u.g/(1-u.g) := by
    rw [div_le_div_iff₀ (by norm_num) (sub_pos.mpr h.g_lt_one)]
    linarith [h.2.1.1]
  have hw : u.q+u.r ≤ 1 := by linarith [show u.r ≤ 1-u.q from h.r.2]
  have hqr := add_le_add hq.2 hr.2
  have ht := moment_tangent (x := q+r) (y := u.q+u.r) (k := 0.72/0.28) (by norm_num)
  have ht' : sqrt (1+(0.72/0.28)*(u.q+u.r)^2) ≤
      sqrt (1+u.g*(u.q+u.r)^2/(1-u.g)) := by
    rw [← div_mul_eq_mul_div]
    exact Real.sqrt_le_sqrt (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcr (sq_nonneg _)))
  have hu := mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hqr)
  have hp := mul_le_mul (show B-l ≤ pos (B-l) from le_max_left _ _)
    (sub_le_sub hw (le_refl (q+r))) (sub_nonneg.mpr hqr) (le_max_right _ _)
  have h₀ := mul_le_mul_of_nonneg_left hD hq₀
  have h₁ := mul_le_mul_of_nonneg_left hB hr₀
  have h₂ := mul_le_mul_of_nonneg_left (h.db_bounds.2.le.trans hB) (sub_nonneg.mpr hq.2)
  have h₃ := mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hr.2)
  linarith only [ht,ht',hu,hp,h₀,h₁,h₂,h₃,hloss,hs.2.2.2.2.2.2.1]

end Data
end Sharp.Prices
