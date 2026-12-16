module

public import ProphetSecretary.Proofs.Prices.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Prices

/-! ran-num.tex, Integrating the price estimates.

For each price interval, integrate the affine weight exactly. The lower
bound on the mean weight is obtained by separately rounding down the
remaining length b-v and the length v-u of the current interval. -/

namespace Grid

def point (u v : ℝ) (n i : ℕ) := u + (v-u)*i/n
def weight (n i : ℕ) : ℝ := (2*(n:ℝ)-2*i-1)/(2*n)

variable {u v b : ℝ} {n i : ℕ} {f : ℝ → ℝ}

theorem point_zero (u v : ℝ) (n : ℕ) : point u v n 0 = u := by simp [point]
theorem point_last (u v : ℝ) (hn : 0 < n) : point u v n n = v := by
  simp [point, (show (n:ℝ) ≠ 0 by positivity)]

theorem point_mono (huv : u ≤ v) (n : ℕ) : Monotone (point u v n) := by
  intro i j hij
  unfold point
  have := sub_nonneg.mpr huv
  gcongr

theorem point_length (u v : ℝ) (n i : ℕ) :
    point u v n (i+1)-point u v n i = (v-u)/n := by
  unfold point
  push_cast
  ring

theorem weight_nonneg (hi : i < n) : 0 ≤ weight n i := by
  have h : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
  exact div_nonneg (by linarith) (by positivity)

theorem weight_eq (u v b : ℝ) (i : ℕ) (hn : 0 < n) :
    b - (point u v n i + point u v n (i+1))/2 = (b-v) + (v-u)*weight n i := by
  unfold point weight
  push_cast
  field_simp
  ring

theorem affine_integral (x y b ρ : ℝ) :
    (∫ t in x..y, (b-t)*ρ) = (y-x)*ρ*(b-(x+y)/2) := by
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub intervalIntegrable_const ((show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

theorem cell_bounds (hf : ∀ x y, IntervalIntegrable f volume x y)
    (huv : u ≤ v) (hvb : v ≤ b) (hi : i < n) {g r ρ : ℝ}
    (hg : g ∈ Icc 0 (v-u)) (hr : r ∈ Icc 0 (b-v)) (hρ : 0 ≤ ρ)
    (hcell : ∀ t ∈ Ioo (point u v n i) (point u v n (i+1)), ρ ≤ f t) :
    g*ρ/n ≤ ∫ t in point u v n i..point u v n (i+1), f t ∧
    g*ρ*(r + g*weight n i)/n ≤ ∫ t in point u v n i..point u v n (i+1), (b-t)*f t := by
  have hn := Nat.zero_lt_of_lt hi
  have hxy := point_mono huv n (Nat.le_succ i)
  have hy : point u v n (i+1) ≤ b :=
    (point_mono huv n (show i+1 ≤ n from hi)).trans ((point_last u v hn).le.trans hvb)
  have h₀ : g*ρ/n ≤ (v-u)/n*ρ := by
    rw [div_mul_eq_mul_div]
    gcongr
    exact hg.2
  constructor
  · have hl := intervalIntegral.integral_mono_on_of_le_Ioo hxy
      (intervalIntegrable_const (c := ρ)) (hf _ _) hcell
    rw [intervalIntegral.integral_const, smul_eq_mul, point_length] at hl
    exact h₀.trans hl
  have hl := intervalIntegral.integral_mono_on_of_le_Ioo hxy
    (f := fun t => (b-t)*ρ) (g := fun t => (b-t)*f t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    ((hf _ _).continuousOn_mul (by fun_prop))
    (fun t ht => mul_le_mul_of_nonneg_left (hcell t ht) (sub_nonneg.mpr (ht.2.le.trans hy)))
  rw [affine_integral, point_length, weight_eq _ _ _ _ hn] at hl
  refine le_trans ?_ hl
  rw [← div_mul_eq_mul_div]
  have hw := weight_nonneg hi
  have hg₀ := hg.1
  have hr₀ := hr.1
  exact mul_le_mul h₀ (add_le_add hr.2 (mul_le_mul_of_nonneg_right hg.2 hw))
    (by positivity) (h₀.trans' (by positivity))

theorem grid_bounds (hf : ∀ x y, IntervalIntegrable f volume x y)
    (huv : u ≤ v) (hvb : v ≤ b) (hn : 0 < n) {g r : ℝ} {ρ : ℕ → ℝ}
    (hg : g ∈ Icc 0 (v-u)) (hr : r ∈ Icc 0 (b-v))
    (hcell : ∀ i < n, 0 ≤ ρ i ∧
      ∀ t ∈ Ioo (point u v n i) (point u v n (i+1)), ρ i ≤ f t) :
    (∑ i ∈ Finset.range n, g*ρ i)/n ≤ ∫ t in u..v, f t ∧
    (∑ i ∈ Finset.range n, g*ρ i*(r+g*weight n i))/n ≤ ∫ t in u..v, (b-t)*f t := by
  have hc := fun i hi => cell_bounds hf huv hvb hi hg hr (hcell i hi).1 (hcell i hi).2
  have hs (F : ℝ → ℝ) (hF : ∀ x y, IntervalIntegrable F volume x y) :
      ∑ i ∈ Finset.range n, (∫ t in point u v n i..point u v n (i+1), F t) =
        ∫ t in u..v, F t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hF _ _),
      point_zero, point_last _ _ hn]
  rw [← hs f hf, ← hs (fun t => (b-t)*f t) (fun x y => (hf x y).continuousOn_mul (by fun_prop)),
    Finset.sum_div, Finset.sum_div]
  exact ⟨Finset.sum_le_sum (fun i hi => (hc i (Finset.mem_range.mp hi)).1),
    Finset.sum_le_sum (fun i hi => (hc i (Finset.mem_range.mp hi)).2)⟩

end Grid
end Sharp.Prices

namespace Sharp.Prices.Data
open Grid
variable {u : Data}

/-- These are the two sums in lean/inputs/secretary/prices/exclude.cpp. The
first gap has an additional contribution from the second gap in the
weighted sum. -/
theorem density_sums (h : u.ranges) (hs : u.scalars) (hd : u.densities)
    {n : ℕ} (hn : 0 < n) {g r : ℝ} (hg : g ∈ Icc 0 (u.a-u.d))
    (hr : r ∈ Icc 0 (u.b-u.a)) (ρ τ : ℕ → ℝ)
    (hρ : ∀ i < n, 0 ≤ ρ i ∧ ∀ t ∈ Ioo (point u.d u.a n i) (point u.d u.a n (i+1)),
      ρ i ≤ u.density u.σ t)
    (hτ : ∀ i < n, 0 ≤ τ i ∧ ∀ t ∈ Ioo (point u.a u.b n i) (point u.a u.b n (i+1)),
      τ i ≤ u.density u.σ t) :
    (∑ i ∈ Finset.range n, (g*ρ i + r*τ i))/n ≤ u.m ∧
    (∑ i ∈ Finset.range n, (g*ρ i*(r+g*weight n i)+r*τ i*(r*weight n i)))/n ≤ u.I := by
  have hf := density_integrable h hs
  have h₁ := grid_bounds hf h.da.le h.ab.le hn hg hr hρ
  have h₂ := grid_bounds hf h.ab.le (le_refl u.b) hn hr
    (show (0:ℝ) ∈ Icc 0 (u.b-u.b) by simp) hτ
  simp only [zero_add] at h₂
  have h₃ := hd u.σ u.σ_lowerTime
  have hi (x y : ℝ) : IntervalIntegrable (fun t => (u.b-t)*u.density u.σ t) volume x y :=
    (hf x y).continuousOn_mul (by fun_prop)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, add_div, add_div]
  exact ⟨(add_le_add h₁.1 h₂.1).trans
    ((intervalIntegral.integral_add_adjacent_intervals (hf _ _) (hf _ _)).le.trans h₃.1),
    (add_le_add h₁.2 h₂.2).trans
      ((intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)).le.trans h₃.2.1)⟩

/-- Improve the bounds on the gain and on r, including when a gap
touches zero. The actual upper bound on the second gap is positive. -/
theorem density_update (h : u.ranges) (hs : u.scalars)
    {m I t H : ℝ} (hm : m ∈ Icc 0 u.m) (hI : I ≤ u.I)
    (ht : t ∈ Icc 0 (T₀ u.l)) (hH : u.b-u.a ≤ H) :
    let gain := max I (t*m^2/2)
    gain ≤ u.I ∧ m ≤ high*u.w ∧ gain ≤ high*u.w*H ∧ max m (gain/H)/high ≤ u.r := by
  have hh : 0 < high := by norm_num [high]
  have hH' := (sub_pos.mpr h.ab).trans_le hH
  have hi : max I (t*m^2/2) ≤ u.I := by
    refine max_le hI (le_trans ?_ hs.1.1)
    have ht' := ht.1
    have hm' := hm.1
    gcongr
    · exact h.T_pos.le
    · exact ht.2
    · exact hm.2
  have hm' : u.m ≤ high*u.r := mul_le_mul_of_nonneg_right h.2.1.2 h.r.1.le
  have hr := mul_le_mul_of_nonneg_left h.r.2 hh.le
  have hb := hi.trans (hs.1.2.trans (mul_le_mul hm' hH
    (sub_nonneg.mpr h.ab.le) (mul_nonneg hh.le h.r.1.le)))
  refine ⟨hi, hm.2.trans (hm'.trans hr), hb.trans (mul_le_mul_of_nonneg_right hr hH'.le),
    (div_le_iff₀ hh).mpr ?_⟩
  rw [mul_comm u.r]
  exact max_le (hm.2.trans hm') ((div_le_iff₀ hH').mpr hb)

end Sharp.Prices.Data
