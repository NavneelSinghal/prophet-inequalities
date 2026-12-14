module

public import ProphetSecretary.Proofs.IID.CommonSchedule
import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real MeasureTheory Set

namespace Sharp.IID.Common

private def denom (g x : ℝ) := (1-g)*exp x + g*(1+x)
private def first (g x : ℝ) := (1-g)*exp x + g
private def second (g x : ℝ) := (1-g)*exp x
private def slope (g x : ℝ) := (-g * first g x) / (denom g x)^2
private def curve (g x : ℝ) :=
  (g / denom g x) * (2 * (first g x / denom g x)^2 - second g x / denom g x)

variable {g x : ℝ}

private lemma parts (hg : g ∈ Ioo (0:ℝ) 1) (hx : 0 ≤ x) :
    1 ≤ denom g x ∧ first g x ∈ Icc 0 (denom g x) ∧ second g x ∈ Icc 0 (denom g x) := by
  have he := mul_le_mul_of_nonneg_left (one_le_exp_iff.mpr hx) (sub_nonneg.mpr hg.2.le)
  have hz := mul_nonneg hg.1.le hx
  unfold denom first second
  constructor
  · linarith
  constructor <;> constructor <;> linarith [hg.1, hg.2]

private lemma d_denom (g x : ℝ) : HasDerivAt (denom g) (first g x) x := by
  have h := ((Real.hasDerivAt_exp x).const_mul (1-g)).add
    (((hasDerivAt_id' x).const_add 1).const_mul g)
  exact h.congr_deriv (by rw [mul_one]; rfl)

private lemma dφ (hg : g ∈ Ioo (0:ℝ) 1) (hx : 0 ≤ x) :
    HasDerivAt (φ g) (slope g x) x := by
  have hd := zero_lt_one.trans_le (parts hg hx).1
  refine ((hasDerivAt_const x g).div (d_denom g x) hd.ne').congr_deriv ?_
  unfold slope
  ring

private lemma d_slope (hg : g ∈ Ioo (0:ℝ) 1) (hx : 0 ≤ x) :
    HasDerivAt (slope g) (curve g x) x := by
  have hd := zero_lt_one.trans_le (parts hg hx).1
  have hp : HasDerivAt (first g) (second g x) x :=
    ((Real.hasDerivAt_exp x).const_mul (1-g)).add_const g
  refine ((hp.const_mul (-g)).div ((d_denom g x).pow 2)
    (pow_ne_zero _ hd.ne')).congr_deriv ?_
  unfold curve
  simp only [Pi.pow_apply]
  push_cast
  field_simp
  ring

/-- The denominator and each of its first two derivatives are positive.
Dividing by the denominator gives three factors in the unit interval. -/
private lemma curve_bound (hg : g ∈ Ioo (0:ℝ) 1) (hx : 0 ≤ x) : |curve g x| ≤ 2 := by
  obtain ⟨hd,hp,hq⟩ := parts hg hx
  have hd' := zero_lt_one.trans_le hd
  have hg' := (div_le_one hd').mpr (hg.2.le.trans hd)
  have hp' := (div_le_one hd').mpr hp.2
  have hq' := (div_le_one hd').mpr hq.2
  have hs := pow_le_one₀ (div_nonneg hp.1 hd'.le) hp' (n := 2)
  rw [curve, abs_mul, abs_of_nonneg (div_nonneg hg.1.le hd'.le)]
  refine (mul_le_of_le_one_left (abs_nonneg _) hg').trans ?_
  rw [abs_le]
  constructor
  · linarith only [hq',sq_nonneg (first g x / denom g x)]
  · linarith only [hs,div_nonneg hq.1 hd'.le]

/-- One step of the common-cutoff quadrature in validated-numerics.tex. -/
theorem trap (g l r : ℝ) (hg : g ∈ Ioo (0:ℝ) 1) (hl : 0 ≤ l) (hr : l ≤ r) :
    |θ g r - θ g l - (r-l)*(φ g l+φ g r)/2| ≤ (r-l)^3/6 := by
  rcases hr.eq_or_lt with rfl | hlt
  · simp
  have hx {x : ℝ} (h : x ∈ Icc l r) := hl.trans h.1
  have he : EqOn (derivWithin (φ g) (Icc l r)) (slope g) (Icc l r) :=
    fun x h => (dφ hg (hx h)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlt x h)
  have h₂ (x : ℝ) (h : x ∈ Icc l r) :
      HasDerivWithinAt (derivWithin (φ g) (Icc l r)) (curve g x) (Icc l r) x :=
    (d_slope hg (hx h)).hasDerivWithinAt.congr (fun _ hy => he hy) (he h)
  have hb (x : ℝ) : |iteratedDerivWithin 2 (φ g) (Icc l r) x| ≤ 2 := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    by_cases h : x ∈ Icc l r
    · rw [(h₂ x h).derivWithin (uniqueDiffOn_Icc hlt x h)]
      exact curve_bound hg (hx h)
    · rw [derivWithin_zero_of_notMem_closure (by rwa [closure_Icc]), abs_zero]
      exact zero_le_two
  have ht := trapezoidal_error_le (a := l) (b := r) (f := φ g) (ζ := 2)
    (by rw [uIcc_of_le hlt.le]; exact fun _ h => (dφ hg (hx h)).differentiableAt.differentiableWithinAt)
    (by rw [uIcc_of_le hlt.le]; exact fun _ h => (h₂ _ h).differentiableWithinAt)
    (by rw [uIcc_of_le hlt.le]; exact hb) (N := 1) zero_lt_one
  have hi {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable (φ g) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact fun _ h => (φ_cont hg (ha.trans h.1)).continuousWithinAt
  have heq : θ g r - θ g l = ∫ x in l..r, φ g x :=
    (eq_sub_iff_add_eq'.mpr
      (intervalIntegral.integral_add_adjacent_intervals (hi le_rfl hl) (hi hl hlt.le))).symm
  rw [trapezoidal_error, trapezoidal_integral_one, abs_of_pos (sub_pos.mpr hlt),
    Nat.cast_one, abs_sub_comm] at ht
  rw [heq, ← div_mul_eq_mul_div]
  exact ht.trans_eq (by ring)

end Sharp.IID.Common
