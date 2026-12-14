module

public import ProphetSecretary.Proofs.Prices.Loss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Prices

/-! ran-num.tex, comparison at the upper amount. -/

namespace Data
variable {u : Data}

/-- For scalar candidates the coefficient of the cubic is nonnegative
even without referring to the original game. Indeed I/(g*(b-d)) ≤ r,
and w+w²/2 ≤ l. -/
theorem multiplier_nonneg (h : u.ranges) (hs : u.scalars) :
    0 ≤ u.l-u.I/(u.g*(u.b-u.d))-u.z-u.z^2/2 := by
  have hw := h.w_pos
  have hw' : |u.w| < 1 := by rw [abs_of_pos hw]; linarith [h.w_lt]
  have hl := sum_le_hasSum (Finset.range 2)
    (fun i _ => div_nonneg (pow_nonneg hw.le _) (by positivity))
    (Real.hasSum_pow_div_log_of_abs_lt_one hw')
  have he : log (1-u.w) = -u.l := by simp [w,q]
  rw [he] at hl
  norm_num [Finset.sum_range_succ] at hl
  have hI : u.I/(u.g*(u.b-u.d)) ≤ u.r := by
    rw [div_le_iff₀ (mul_pos h.g_pos (sub_pos.mpr (h.da.trans h.ab)))]
    refine hs.1.2.trans ?_
    unfold m
    linarith only [mul_le_mul_of_nonneg_left h.da.le (mul_pos h.g_pos h.r.1).le]
  have hz := pow_le_pow_left₀ h.z_nonneg h.z_lt_w.le 2
  unfold z at hz ⊢
  linarith only [hI,hw,hl,hz]

theorem lb_le (h : u.ranges) : u.lb ≤ u.l := by
  have hw : 0 < 1-u.w := by linarith [h.w_lt]
  have hl := Real.log_le_log hw (sub_le_sub_left h.z_lt_w.le 1)
  have he : log (1-u.w) = -u.l := by simp [w,q]
  unfold lb
  linarith

theorem pre_upper (h : u.ranges) {L B t s : ℝ} (hL : u.l ≤ L)
    (hB : u.lb ≤ B) (ht : t ≤ T₀ u.l) (hs : u.b-u.db ≤ s) :
    let ω := min (1/2) (2*s^2)
    u.preMax ≤ min (1-t) (ω*L+(1/2-ω)*B) := by
  let ω := min (1/2) (2*s^2)
  have hω : 0 ≤ ω := le_min (by norm_num) (by positivity)
  have hω' : ω ≤ 1/2 := min_le_left _ _
  have hx := sub_nonneg.mpr h.db_bounds.2.le
  have hw : min (1/2) (2*(u.b-u.db)^2) ≤ ω := by unfold ω; gcongr
  refine min_le_min (sub_le_sub_left ht _) ?_
  have h₀ := mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr (lb_le h))
  have h₁ := mul_le_mul_of_nonneg_left hL hω
  have h₂ := mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hω')
  change _ ≤ ω*L+(1/2-ω)*B
  linarith only [h₀,h₁,h₂]

/-- The box may round the vertex in opposite directions in the linear
and quadratic terms. -/
theorem quadratic_vertex {z Z a b x y : ℝ} (hz : z ∈ Icc 0 Z)
    (ha : 0 ≤ a) (hb : 0 < b) (hx : x ∈ Icc 0 (min Z (a/b)))
    (hy : min Z (a/b) ≤ y) :
    a*z-b*z^2/2 ≤ a*y-b*x^2/2 := by
  let v := min Z (a/b)
  have hv : a*z-b*z^2/2 ≤ a*v-b*v^2/2 := by
    have hv₀ := (le_div_iff₀ hb).mp (min_le_right Z (a/b))
    rcases le_total z v with h | h
    · have h₁ : v*b ≤ a := hv₀
      have h₂ := mul_le_mul_of_nonneg_right h hb.le
      linarith only [mul_nonneg (sub_nonneg.mpr h)
        (show 0 ≤ 2*a-b*v-b*z by linarith only [h₁,h₂])]
    rcases min_choice Z (a/b) with he | he
    · rw [show v = z from le_antisymm h (hz.2.trans he.ge)]
    have hev : v*b = a := by rw [show v = a/b from he,div_mul_cancel₀ _ hb.ne']
    linarith only [mul_nonneg hb.le (sq_nonneg (z-v)),
      congrArg (fun t => t*z) hev, congrArg (fun t => t*v) hev]
  exact hv.trans (sub_le_sub (mul_le_mul_of_nonneg_left hy ha)
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 2) hb.le) (by norm_num)))

theorem quadratic_bound (h : u.ranges) (hs : u.scalars) (ht : u.trials)
    {r t L H B b : ℝ} (hr : r ∈ Icc 0 (1-u.preMax-high)) (ht' : t ∈ Icc 0 (T₀ u.l))
    (hL : 4*(u.b-u.db)^3/3 ≤ L) (hH : max (u.loss 0) (u.loss (u.V-u.b)) ≤ H)
    (hB : u.l-u.I/(u.g*(u.b-u.d)) ≤ B) (hb : b ∈ Icc 0 u.b) :
    1/2-high+(1-high)*b ≤
      (L*B-t*r^2/2)+(H-L-t*r*high)*u.z-(L+t*high^2)*u.z^2/2 := by
  have hc : 0 < high := by norm_num [high]
  have hz := h.z_nonneg
  have hr₀ := hr.1
  have hm := multiplier_nonneg h hs
  have hL₀ : 0 ≤ L := by
    have := sub_pos.mpr h.db_bounds.2
    exact le_trans (by positivity) hL
  have h₀ := sub_le_sub_left h.2.1.2 (1/2)
  have h₁ := mul_le_mul (sub_le_sub_left h.2.1.2 1) hb.2 hb.1 (sub_pos.mpr h.g_lt_one).le
  have h₂ := mul_le_mul hL (sub_le_sub (sub_le_sub hB le_rfl) le_rfl) hm hL₀
  have h₃ := mul_le_mul_of_nonneg_left hH hz
  have h₄ : r+high*u.z ≤ pos (1-u.preMax-high+high*u.z) :=
    (add_le_add hr.2 le_rfl).trans (le_max_left _ _)
  have h₅ := mul_le_mul (div_le_div_of_nonneg_right ht'.2 (by norm_num : (0:ℝ) ≤ 2))
    (pow_le_pow_left₀ (by positivity) h₄ 2) (sq_nonneg _) (div_nonneg h.T_pos.le (by norm_num))
  have hcomp := ht.2.2
  unfold comparison at hcomp
  linarith only [hcomp,h₀,h₁,h₂,h₃,h₅]

end Data
end Sharp.Prices
