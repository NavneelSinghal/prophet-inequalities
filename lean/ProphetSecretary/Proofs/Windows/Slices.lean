module

public import ProphetSecretary.Proofs.Windows.UniformRank

/-! Slicing the region t < Qᵢ(u) in both directions, as in win.tex:605–611. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Key
open Percentile

def average (Z : Fn) (r : ℝ) : ℝ := ∫ t, Z (t * r) ∂uniform

lemma meas_average {Z : Fn} (hZ : Measurable Z) : Measurable (average Z) :=
  ((hZ.comp (measurable_snd.mul measurable_fst)).stronglyMeasurable.integral_prod_right'
    (ν := uniform)).measurable

lemma mul_unit {x y : ℝ} (hx : x ∈ unit) (hy : y ∈ unit) : x * y ∈ unit :=
  ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_left hy.1 hx.2).trans hy.2⟩

lemma bound_average {Z : Fn} {K : ℝ} (hK : ∀ x ∈ unit, |Z x| ≤ K) :
    ∀ x ∈ unit, |average Z x| ≤ K := by
  intro x hx
  unfold average
  rw [← Real.norm_eq_abs]
  have h : ∀ᵐ t ∂uniform, ‖Z (t*x)‖ ≤ K := by
    filter_upwards [ae_open] with t ht
    rw [Real.norm_eq_abs]
    exact hK _ (mul_unit (Ioo_subset_Icc_self ht) hx)
  simpa [measureReal_def] using norm_integral_le_of_norm_le_const h

lemma uniform_interval (Z : Fn) : (∫ t, Z t ∂uniform) = ∫ t in (0:ℝ)..1, Z t :=
  (intervalIntegral.integral_of_le zero_le_one).symm

lemma upper_slice (f : Fn) {x : ℝ} (hx : x ∈ unit) :
    (∫ u, (Ioi x).indicator f u ∂uniform) = ∫ u in x..1, f u := by
  rw [integral_indicator measurableSet_Ioi, uniform, Measure.restrict_restrict measurableSet_Ioi,
    inter_comm, Ioc_inter_Ioi, max_eq_right hx.1, intervalIntegral.integral_of_le hx.2]

lemma lower_slice (f : Fn) {x : ℝ} (hx : x ∈ unit) :
    (∫ u, (Iic x).indicator f u ∂uniform) = ∫ u in (0:ℝ)..x, f u := by
  rw [integral_indicator measurableSet_Iic, uniform, Measure.restrict_restrict measurableSet_Iic,
    inter_comm, Ioc_inter_Iic, inf_eq_right.mpr hx.2, intervalIntegral.integral_of_le hx.1]

lemma scaled_average (Z : Fn) (u q : ℝ) :
    (∫ t in (0:ℝ)..q, Z (t*u)) = q * average Z (u*q) := by
  by_cases h : q = 0
  · simp [h]
  unfold average
  rw [uniform_interval]
  have eq (t : ℝ) : Z (t * (u * q)) = Z ((t * q) * u) := by rw [mul_comm u, mul_assoc]
  simp_rw [eq]
  rw [intervalIntegral.integral_comp_mul_right (fun t => Z (t*u)) h, zero_mul, one_mul,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

variable {n : ℕ} (A : System n) (hX : ∀ i, Offer (A.X i)) (i : Fin n)

lemma score_cut (t : ℝ) : 1 - A.ρ i t ∈ unit :=
  ⟨sub_nonneg.mpr measureReal_le_one, sub_le_self _ measureReal_nonneg⟩

include hX

/-- Monotonicity makes the slice an upper interval, except possibly for its
left endpoint. The lower slice has measure precisely 1 - ρᵢ(t). -/
lemma upper_score (t : ℝ) :
    {u | t < A.Q i u} =ᵐ[uniform] Ioi (1-A.ρ i t) := by
  let s := {u | t < A.Q i u}
  have eq : uniform.real sᶜ = 1 - A.ρ i t := by
    rw [measureReal_compl (measurableSet_lt measurable_const (meas_score A hX i))]
    simp [measureReal_def, System.ρ, prob]
  rw [← eq]
  filter_upwards [ae_open, measure_eq_zero_iff_ae_notMem.mp
    (measure_singleton (μ := uniform) (uniform.real sᶜ))] with u hu hne
  have he := uniform_Iic_unit (Ioo_subset_Icc_self hu)
  change t < A.Q i u ↔ uniform.real sᶜ < u
  constructor
  · intro ht
    have hsub : sᶜ ≤ᵐ[uniform] Iic u := by
      filter_upwards [ae_open] with v hv
      exact fun hv' => le_of_not_gt fun huv =>
        hv' (ht.trans_le (mono_score A hX i hu.2 hv.2 huv.le))
    have h := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    exact lt_of_le_of_ne (h.trans_eq he) (Ne.symm hne)
  · intro ht
    by_contra hle
    have hsub : Iic u ≤ᵐ[uniform] sᶜ := by
      filter_upwards [ae_open] with v hv
      exact fun hv' hv'' => hle (lt_of_lt_of_le hv'' (mono_score A hX i hv.2 hu.2 hv'))
    exact ht.not_ge (he.ge.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)))

lemma label_integral (Z : Fn) (hZ : Measurable Z) (hb : ∃ K, ∀ x ∈ unit, |Z x| ≤ K) :
    (∫ t in (0:ℝ)..1, ∫ u in (1-A.ρ i t)..1, Z (t*u)) =
      ∫ u, A.Q i u * average Z (u * A.Q i u) ∂uniform := by
  let f (t u : ℝ) := if t < A.Q i u then Z (t*u) else 0
  have hi : Integrable (Function.uncurry f) (uniform.prod uniform) := by
    obtain ⟨K,hK⟩ := hb
    have hm : Measurable (Function.uncurry f) :=
      Measurable.ite (measurableSet_lt measurable_fst ((meas_score A hX i).comp measurable_snd))
        (hZ.comp (measurable_fst.mul measurable_snd)) measurable_const
    refine Integrable.of_bound hm.aestronglyMeasurable K ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_open,
      Measure.quasiMeasurePreserving_snd.ae ae_open] with p ht hu
    have hk := hK _ (mul_unit (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hu))
    simp only [Function.uncurry, f, Real.norm_eq_abs]
    split
    · exact hk
    · rw [abs_zero]
      exact (abs_nonneg _).trans hk
  rw [← uniform_interval]
  refine Eq.trans ?_ ((integral_integral_swap hi).trans ?_)
  · apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    dsimp only
    rw [← upper_slice _ (score_cut A i t)]
    apply integral_congr_ae
    filter_upwards [upper_score A hX i t] with u hu
    exact if_congr hu.symm rfl rfl
  · apply integral_congr_ae
    refine ae_of_all _ fun u => ?_
    dsimp only
    rw [← scaled_average, ← lower_slice _ (score_unit A hX i u)]
    apply integral_congr_ae
    filter_upwards [Iio_ae_eq_Iic (μ := uniform) (a := A.Q i u)] with t ht
    exact if_congr ht rfl rfl

end Sharp.Windows.Key
