module

public import ProphetSecretary.FixedOffer
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical
namespace Sharp.Fixed.Loss


/-! The scalar estimate in fix.tex, lines 740–753. After clearing the
denominator the difference has a nonnegative third derivative and its
first three Taylor coefficients are zero. -/

private theorem from_deriv {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hz : f 0 = 0) (hg : ∀ x ≥ 0, 0 ≤ g x) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (f := f) (f' := g)
    (convex_Ici (0:ℝ)) (fun y _ => (hd y).continuousAt.continuousWithinAt)
    (fun y _ => (hd y).hasDerivWithinAt) (fun y hy => hg y (interior_subset hy))
  exact hz.ge.trans (hm (show (0:ℝ) ∈ Ici 0 from le_rfl) hx hx)

theorem scalar {k p : ℝ} (hp : p ∈ Ico 0 1) (hk : -log (1-p) ≤ k) :
    -log (1-p) - p ≤ (1/2+k/12)*p*(-log (1-p)) := by
  let f := fun x : ℝ => (x^2-6*x+12)*exp x - (x^2+6*x+12)
  let g := fun x : ℝ => (x^2-4*x+6)*exp x - (2*x+6)
  let h := fun x : ℝ => (x^2-2*x+2)*exp x - 2
  have hh : ∀ x ≥ 0, 0 ≤ h x := by
    refine from_deriv (g := fun x => x^2*exp x) (fun x => ?_) (by norm_num [h])
      (fun x _ => by positivity)
    unfold h
    convert (((((hasDerivAt_id' x).pow 2).sub ((hasDerivAt_id' x).const_mul 2)).add_const 2).mul
      (Real.hasDerivAt_exp x)).sub_const 2 using 1
    simp only [Pi.pow_apply, Pi.sub_apply]
    ring
  have hg : ∀ x ≥ 0, 0 ≤ g x := by
    refine from_deriv (fun x => ?_) (by norm_num [g]) hh
    unfold g h
    convert (((((hasDerivAt_id' x).pow 2).sub ((hasDerivAt_id' x).const_mul 4)).add_const 6).mul
      (Real.hasDerivAt_exp x)).sub (((hasDerivAt_id' x).const_mul 2).add_const 6) using 1
    simp only [Pi.pow_apply, Pi.sub_apply]
    ring
  have hf : ∀ x ≥ 0, 0 ≤ f x := by
    refine from_deriv (fun x => ?_) (by norm_num [f]) hg
    unfold f g
    convert (((((hasDerivAt_id' x).pow 2).sub ((hasDerivAt_id' x).const_mul 6)).add_const 12).mul
      (Real.hasDerivAt_exp x)).sub
        ((((hasDerivAt_id' x).pow 2).add ((hasDerivAt_id' x).const_mul 6)).add_const 12) using 1
    simp only [Pi.pow_apply, Pi.sub_apply]
    ring
  have h1 := sub_pos.mpr hp.2
  have h0 := neg_nonneg.mpr (Real.log_nonpos h1.le (sub_le_self 1 hp.1))
  have he := mul_nonneg (hf _ h0) h1.le
  unfold f at he
  rw [exp_neg, exp_log h1, sub_mul, mul_assoc, inv_mul_cancel₀ h1.ne'] at he
  exact le_trans (by linarith only [he] :
      -log (1-p) - p ≤ (1/2+(-log (1-p))/12)*p*(-log (1-p)))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hp.1) h0)

variable {F : Reduction} {i : ℕ}

theorem scale_pos (h : F.base) : 0 < F.G := lt_of_lt_of_le zero_lt_one h.2.2.2.2.2.2.2.2.1
theorem d_pos (h : F.base) : 0 < F.d := h.2.2.2.2.2.1
theorem prob (h : F.base) (hi : i ∈ F.labels) : IsProbabilityMeasure (F.E.G.law i) :=
  let ⟨_,hB⟩ := h.1.1.1
  (hB.2.2.1 i hi.1).1.1
theorem success_mem (h : F.base) (hi : i ∈ F.labels) : F.E.pᵢ i ∈ Ioo 0 1 :=
  (h.2.2.2.2.2.2.2.2.2.2 i hi).1
theorem rate_pos (h : F.base) (hi : i ∈ F.labels) : 0 < F.E.kᵢ i :=
  neg_pos.mpr (Real.log_neg (sub_pos.mpr (success_mem h hi).2)
    (sub_lt_self _ (success_mem h hi).1))
theorem log_finite (h : F.base) (hi : i ∈ F.labels) : IsFiniteMeasure (F.logLaw i) :=
  ⟨(h.2.2.2.2.2.2.2.2.2.2 i hi).2.2.1⟩
theorem log_tail (h : F.base) (hi : i ∈ F.labels) {y : ℝ} (hy : 0 ≤ y) :
    (F.logLaw i).real (Ioi y) = F.logTail i y :=
  (h.2.2.2.2.2.2.2.2.2.2 i hi).2.2.2.2 y hy

theorem log_mass (h : F.base) (hi : i ∈ F.labels) :
    (F.logLaw i).real univ = F.E.kᵢ i := by
  calc
    _ = (F.logLaw i).real (Ioi 0) := by
      apply measureReal_congr
      filter_upwards [(h.2.2.2.2.2.2.2.2.2.2 i hi).2.2.2.1] with x hx
      exact iff_of_true (mem_univ x) ((d_pos h).trans hx)
    _ = _ := log_tail h hi le_rfl

theorem tail_mem (h : F.base) (hi : i ∈ F.labels) {y : ℝ} (hy : 0 ≤ y) :
    F.tail i y ∈ Icc 0 (F.E.pᵢ i) := by
  have := prob h hi
  exact ⟨measureReal_nonneg, measureReal_mono (Ioi_subset_Ioi hy)⟩

theorem log_mem (h : F.base) (hi : i ∈ F.labels) {y : ℝ} (hy : 0 ≤ y) :
    F.logTail i y ∈ Icc 0 (F.E.kᵢ i) := by
  have := log_finite h hi
  rw [← log_tail h hi hy, ← log_mass h hi]
  exact ⟨measureReal_nonneg, measureReal_mono (subset_univ _)⟩

theorem scalar_tail (h : F.base) (hi : i ∈ F.labels) {y : ℝ} (hy : 0 ≤ y) :
    F.logTail i y - F.tail i y ≤ (1/2+F.E.kᵢ i/12)*F.tail i y*F.logTail i y :=
  scalar ⟨(tail_mem h hi hy).1, (tail_mem h hi hy).2.trans_lt (success_mem h hi).2⟩
    (log_mem h hi hy).2

theorem tail_meas (h : F.base) (hi : i ∈ F.labels) : Measurable (F.tail i) := by
  have := prob h hi
  exact Antitone.measurable (fun _ _ hle => measureReal_mono (Ioi_subset_Ioi hle))

theorem log_meas (h : F.base) (hi : i ∈ F.labels) : Measurable (F.logTail i) :=
  (measurable_const.sub (tail_meas h hi)).log.neg

theorem tail_cutoff (h : F.base) (hi : i ∈ F.labels) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y ≥ B, F.tail i y = 0 ∧ F.logTail i y = 0 := by
  obtain ⟨B,hB⟩ := h.1.1.1
  refine ⟨B,hB.1,fun y hy => ?_⟩
  have h0 : F.tail i y = 0 := by
    have := prob h hi
    apply (measureReal_eq_zero_iff).mpr
    convert ae_iff.mp (show ∀ᵐ x ∂F.E.G.law i, x ≤ y from
      (hB.2.2.1 i hi.1).2.mono fun x hx => hx.trans hy) using 2
    ext x; simp
  exact ⟨h0, by simp [Reduction.logTail,h0]⟩


/-! The two independent draws use different normalizing constants. -/

theorem normalizeMark_meas (F : Reduction) : Measurable F.normalizeMark :=
  (measurable_id.sub measurable_const).div_const _

private theorem norm_prob {μ : Law} (hm : 0 < μ.real univ) :
    IsProbabilityMeasure ((normalize μ).map F.normalizeMark) := by
  obtain ⟨h0,h1⟩ := ENNReal.toReal_pos_iff.mp hm
  rw [Measure.isProbabilityMeasure_map_iff (normalizeMark_meas F).aemeasurable]
  constructor
  simp only [normalize, ite_eq_right h0.ne', smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel h0.ne' h1.ne]

theorem draw_prob (h : F.base) (hi : i ∈ F.labels) : IsProbabilityMeasure (F.draw i) :=
  norm_prob (by rw [measureReal_restrict_apply_univ]; exact (success_mem h hi).1)

theorem logDraw_prob (h : F.base) (hi : i ∈ F.labels) : IsProbabilityMeasure (F.logDraw i) :=
  norm_prob (by rw [log_mass h hi]; exact rate_pos h hi)

private theorem norm_tail (h : F.base) {μ : Law} (hm : 0 < μ.real univ) (y : ℝ) :
    ((normalize μ).map F.normalizeMark).real (Ioi (F.normalizeMark y)) =
    μ.real (Ioi y) / μ.real univ := by
  have hp : F.normalizeMark ⁻¹' Ioi (F.normalizeMark y) = Ioi y := by
    ext x; simp [Reduction.normalizeMark, div_lt_div_iff_of_pos_right (scale_pos h)]
  have h0 := (ENNReal.toReal_pos_iff.mp hm).1.ne'
  simp only [Measure.real, Measure.map_apply (normalizeMark_meas F) measurableSet_Ioi,
    hp, normalize, ite_eq_right h0, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, div_eq_inv_mul]

theorem draw_tail (h : F.base) (hi : i ∈ F.labels) {y : ℝ} (hy : 0 ≤ y) :
    (F.draw i).real (Ioi (F.normalizeMark y)) = F.tail i y / F.E.pᵢ i := by
  unfold Reduction.draw
  rw [norm_tail h (by rw [measureReal_restrict_apply_univ]; exact (success_mem h hi).1),
    measureReal_restrict_apply measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi hy),
    measureReal_restrict_apply_univ]
  rfl

theorem logDraw_tail (h : F.base) (hi : i ∈ F.labels) {y : ℝ} (hy : 0 ≤ y) :
    (F.logDraw i).real (Ioi (F.normalizeMark y)) = F.logTail i y / F.E.kᵢ i := by
  unfold Reduction.logDraw
  rw [norm_tail h (by rw [log_mass h hi]; exact rate_pos h hi), log_mass h hi,
    log_tail h hi hy]

theorem logDraw_le (h : F.base) (hi : i ∈ F.labels) {B : ℝ} (hB : 0 ≤ B)
    (hcut : F.logTail i B = 0) : ∀ᵐ x ∂F.logDraw i, x ≤ F.normalizeMark B := by
  have := logDraw_prob h hi
  rw [ae_iff]
  simp only [not_le]
  exact (measureReal_eq_zero_iff (μ := F.logDraw i) (s := Ioi (F.normalizeMark B))).mp
    (by rw [logDraw_tail h hi hB, hcut, zero_div])

end Sharp.Fixed.Loss
