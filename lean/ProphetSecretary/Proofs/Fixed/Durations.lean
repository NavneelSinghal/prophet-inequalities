module

public import ProphetSecretary.Thresholds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Inverting the two affine prices of fix.tex:218–224.
For each pending duration r between the cutoff a and 1 we use the
mark U(r). Its spent duration is obtained by inverting the exponential. -/

open MeasureTheory Set Real

@[expose] public section
noncomputable section
namespace Sharp.Fixed.Param

def delta (x : ℝ) := x - 1 + exp (-x)

theorem delta_bounds {x : ℝ} (hx : 0 < x) :
    0 < delta x ∧ delta x ≤ x^2/2 := by
  unfold delta
  constructor
  · linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')]
  · have h := mul_le_mul_of_nonneg_right (Real.quadratic_le_exp_of_nonneg hx.le)
      (by nlinarith [sq_nonneg (x-1)] : 0 ≤ 1 - x + x^2/2)
    rw [Real.exp_neg, ← one_div]
    suffices 1 / exp x ≤ 1 - x + x^2/2 by linarith
    rw [div_le_iff₀ (exp_pos x)]
    linarith only [h, pow_nonneg hx.le 4]

def spent (l a r : ℝ) :=
  min (r - log (1 - delta (l*a)/(l*r))/l) 1

variable {l a r : ℝ}

theorem delta_lt (hl : 0 < l) (ha : 0 < a) (har : a ≤ r) (hr : l*r < 1) :
    delta (l*a) < l*r := by
  have hr₀ := mul_pos hl (ha.trans_le har)
  have hd := (delta_bounds (mul_pos hl ha)).2
  linarith [pow_le_pow_left₀ (mul_pos hl ha).le (mul_le_mul_of_nonneg_left har hl.le) 2,
    mul_lt_mul_of_pos_right hr hr₀]

theorem spent_bounds (hl : 0 < l) (ha : 0 < a) (har : a ≤ r) (hr : l*r < 1)
    (hr₁ : r ≤ 1) : spent l a r ∈ Icc r 1 := by
  have hd := delta_lt hl ha har hr
  have h := Real.log_le_sub_one_of_pos
    (sub_pos.mpr ((div_lt_one (mul_pos hl (ha.trans_le har))).mpr hd))
  have h' := div_nonneg (delta_bounds (mul_pos hl ha)).1.le (mul_pos hl (ha.trans_le har)).le
  exact ⟨le_min ((le_sub_self_iff r).mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hl.le))
    hr₁, min_le_right _ _⟩

theorem spent_cont (hl : 0 < l) (hu : l < 1) (ha : 0 < a) :
    ContinuousOn (spent l a) (Icc a 1) := by
  have h : ContinuousOn (fun r : ℝ => 1 - delta (l*a)/(l*r)) (Icc a 1) :=
    continuousOn_const.sub (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      fun r hr => (mul_pos hl (ha.trans_le hr.1)).ne')
  have h' := h.log (fun r hr => (sub_pos.mpr ((div_lt_one
    (mul_pos hl (ha.trans_le hr.1))).mpr (delta_lt hl ha hr.1 (by
      linarith [mul_le_mul_of_nonneg_left hr.2 hl.le])))).ne')
  exact (continuousOn_id.sub (h'.div_const l)).inf continuousOn_const

theorem after_eq (hl : 0 < l) (ha : 0 < a) (har : a ≤ r) :
    1 - l*(affine l a).U r =
      (1 - delta (l*a)/(l*r))*exp (-l*(r-a)) := by
  have hr := ha.trans_le har
  simp only [affine, pos, max_eq_left (sub_nonneg.mpr har), I, delta]
  rw [show -l*r = -(l*a) + -l*(r-a) by ring, Real.exp_add]
  field_simp
  ring

private theorem mono_before (hl : 0 < l) {s : ℝ} (hs : 0 < s) (hsa : s < a) :
    (affine l a).U s < (affine l a).U a := by
  have ha := hs.trans hsa
  have hx := Real.add_one_le_exp (-l*(a-s))
  have hy := mul_le_mul_of_nonneg_left hx (exp_nonneg (-l*s))
  rw [← Real.exp_add, show -l*s + -l*(a-s) = -l*a by ring] at hy
  have hz := mul_lt_mul_of_pos_right (Real.add_one_lt_exp (mul_pos hl hs).ne')
    (exp_pos (-l*s))
  rw [← Real.exp_add, show l*s + -l*s = 0 by ring, Real.exp_zero] at hz
  simp only [affine, pos, max_eq_right (sub_nonpos.mpr hsa.le), sub_self, max_self,
    I, mul_zero, Real.exp_zero, sub_self, zero_div, add_zero, zero_mul, sub_zero]
  field_simp
  rw [mul_comm s l, ← neg_mul, ← neg_mul]
  linarith only [mul_le_mul_of_nonneg_left hy hs.le,
    mul_lt_mul_of_pos_left hz (sub_pos.mpr hsa)]

theorem mono_after (hl : 0 < l) (ha : 0 < a) {s t : ℝ} (has : a ≤ s)
    (hst : s < t) (ht : l*t < 1) : (affine l a).U s < (affine l a).U t := by
  have hs := ha.trans_le has
  have ht₀ := hs.trans hst
  have hd := delta_lt hl ha has (by linarith [mul_lt_mul_of_pos_left hst hl])
  have hprod : delta (l*a)*(1+l*t) < (l*s)*(l*t) := by
    have h := mul_lt_mul_of_pos_left (show 1+l*t < 2 by linarith)
      (delta_bounds (mul_pos hl ha)).1
    have h' := mul_le_mul (mul_le_mul_of_nonneg_left has hl.le)
      (mul_le_mul_of_nonneg_left (has.trans hst.le) hl.le)
      (mul_pos hl ha).le (mul_pos hl hs).le
    linarith only [h, h', (delta_bounds (mul_pos hl ha)).2]
  have h : 1 - delta (l*a)/(l*t) < (1 - delta (l*a)/(l*s))*exp (l*(t-s)) := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
      (sub_nonneg.mpr ((div_le_one (mul_pos hl hs)).mpr hd.le)))
    field_simp
    linarith only [mul_lt_mul_of_pos_right hprod (sub_pos.mpr hst)]
  have h' := mul_lt_mul_of_pos_right h (exp_pos (-l*(t-a)))
  rw [mul_assoc, ← Real.exp_add, show l*(t-s) + -l*(t-a) = -l*(s-a) by ring,
    ← after_eq hl ha (has.trans hst.le), ← after_eq hl ha has] at h'
  exact lt_of_mul_lt_mul_left (by linarith : l*(affine l a).U s < l*(affine l a).U t) hl.le

theorem pending_pos (hl : 0 < l) (ha : 0 < a) (har : a ≤ r) :
    0 < (affine l a).U r := by
  have h := div_pos (delta_bounds (mul_pos hl ha)).1 (mul_pos hl (ha.trans_le har))
  have h' := mul_pos h (exp_pos (-l*(r-a)))
  have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hl.le) (sub_nonneg.mpr har))
  exact pos_of_mul_pos_right (by linarith [after_eq hl ha har] :
    0 < l*(affine l a).U r) hl.le

private theorem duration {P : ℝ → Prop} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ s ∈ Ioo (0:ℝ) 1, P s ↔ s < b) :
    (∫ s in (0:ℝ)..1, ind (P s)) = min b 1 := by
  classical
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  calc
    _ = ∫ s in Ioo (0:ℝ) 1, (Iio b).indicator (1 : ℝ → ℝ) s := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      simp [ind, h s hs, Set.indicator]
    _ = _ := by
      rw [setIntegral_indicator measurableSet_Iio, Ioo_inter_Iio, min_comm (1:ℝ) b]
      change (∫ _ in Ioo (0:ℝ) (min b 1), (1:ℝ)) = _
      rw [setIntegral_const, Real.volume_real_Ioo, sub_zero, max_eq_left (le_min hb zero_le_one),
          smul_eq_mul, mul_one]

theorem pending_duration (hl : 0 < l) (hu : l < 1) (ha : 0 < a) (har : a ≤ r)
    (hr : r ≤ 1) : (affine l a).r ((affine l a).U r) = r := by
  have hlt : l*r < 1 := by linarith [mul_le_mul_of_nonneg_left hr hl.le]
  unfold Schedule.r
  refine (duration (ha.le.trans har) ?_).trans (min_eq_left hr)
  intro s hs
  rcases lt_trichotomy s r with h|h|h
  · refine iff_of_true ?_ h
    rcases lt_or_ge s a with hsa|hsa
    · apply (mono_before hl hs.1 hsa).trans_le
      rcases har.eq_or_lt with he|hlt'
      · rw [he]
      exact (mono_after hl ha le_rfl hlt' hlt).le
    exact mono_after hl ha hsa h hlt
  · simp [h]
  · exact iff_of_false (not_lt.mpr (mono_after hl ha har h (by
      linarith [mul_lt_mul_of_pos_left hs.2 hl])).le) (not_lt.mpr h.le)

theorem spent_duration (hl : 0 < l) (ha : 0 < a) (har : a ≤ r) (hr : l*r < 1) :
    (affine l a).h ((affine l a).U r) = spent l a r := by
  have hd := sub_pos.mpr ((div_lt_one (mul_pos hl (ha.trans_le har))).mpr
    (delta_lt hl ha har hr))
  have h' := Real.log_nonpos hd.le (sub_le_self _
    (div_nonneg (delta_bounds (mul_pos hl ha)).1.le (mul_pos hl (ha.trans_le har)).le))
  unfold Schedule.h spent
  apply duration (sub_nonneg.mpr ((div_nonpos_of_nonpos_of_nonneg h' hl.le).trans (ha.le.trans har)))
  intro s _
  change (1-exp (-l*(s-a)))/l < (affine l a).U r ↔ _
  rw [div_lt_iff₀ hl, mul_comm _ l, sub_lt_comm, after_eq hl ha har,
    ← Real.log_lt_log_iff (mul_pos hd (exp_pos _)) (exp_pos _),
    Real.log_mul hd.ne' (exp_ne_zero _), Real.log_exp, Real.log_exp, lt_sub_comm,
    div_lt_iff₀ hl]
  constructor <;> intro hh <;> linarith

end Sharp.Fixed.Param
