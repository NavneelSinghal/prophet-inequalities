module

public import ProphetSecretary.Proofs.Windows.Slices

/-! The logarithmic weight in win.tex:610–612, with absolute integrability
of the triangular integral verified before changing the order. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Key
open Percentile

def triangle (Z : Fn) (r x : ℝ) := if x ≤ r then r⁻¹ * Z x else 0

lemma average_triangle (Z : Fn) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    average Z r = ∫ x, triangle Z r x ∂uniform := by
  change average Z r = ∫ x, (Iic r).indicator (fun x => r⁻¹ * Z x) x ∂uniform
  rw [lower_slice _ (Ioo_subset_Icc_self hr), average, uniform_interval,
    intervalIntegral.integral_comp_mul_right Z hr.1.ne', zero_mul, one_mul, smul_eq_mul,
    intervalIntegral.integral_const_mul]

lemma triangle_integrable {Z : Fn} (hZ : Measurable Z) (hb : ∃ K, ∀ x ∈ unit, |Z x| ≤ K) :
    Integrable (Function.uncurry (triangle Z)) (uniform.prod uniform) := by
  obtain ⟨K,hK⟩ := hb
  have hm : Measurable (Function.uncurry (triangle Z)) :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      (measurable_fst.inv.mul (hZ.comp measurable_snd)) measurable_const
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · have hi : Integrable Z uniform := by
      refine Integrable.of_bound hZ.aestronglyMeasurable K ?_
      filter_upwards [ae_open] with x hx using
        (Real.norm_eq_abs _).trans_le (hK x (Ioo_subset_Icc_self hx))
    exact ae_of_all _ fun r => (hi.const_mul r⁻¹).indicator measurableSet_Iic
  · let W := fun x => |Z x|
    have hW : ∀ x ∈ unit, |W x| ≤ K := fun x hx => by simpa [W] using hK x hx
    have hi : Integrable (average W) uniform := by
      refine Integrable.of_bound (meas_average (Z := W) (by simpa [Real.norm_eq_abs] using hZ.norm)).aestronglyMeasurable K ?_
      filter_upwards [ae_open] with r hr
      rw [Real.norm_eq_abs]
      exact bound_average hW r (Ioo_subset_Icc_self hr)
    apply hi.congr
    filter_upwards [ae_open] with r hr
    rw [average_triangle W hr]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    simp only [Function.uncurry, triangle, W, Real.norm_eq_abs]
    split <;> simp [abs_mul, abs_of_pos hr.1]

lemma average_integral (Z : Fn) (hZ : Measurable Z) (hb : ∃ K, ∀ x ∈ unit, |Z x| ≤ K) :
    (∫ r, average Z r ∂uniform) = ∫ x in (0:ℝ)..1, -log x * Z x := by
  rw [← uniform_interval]
  refine Eq.trans (integral_congr_ae ?_) ((integral_integral_swap
    (triangle_integrable hZ hb)).trans (integral_congr_ae ?_))
  · filter_upwards [ae_open] with r hr using average_triangle Z hr
  · filter_upwards [ae_open] with x hx
    have h : (fun r => triangle Z r x) =ᵐ[uniform]
        (Ioi x).indicator (fun r => r⁻¹ * Z x) := by
      filter_upwards [Ioi_ae_eq_Ici (μ := uniform) (a := x)] with r hr
      exact if_congr hr.symm rfl rfl
    have h0 : (0 : ℝ) ∉ uIcc x 1 := by
      rw [uIcc_of_le hx.2.le]
      exact fun h => hx.1.not_ge h.1
    rw [integral_congr_ae h, upper_slice _ (Ioo_subset_Icc_self hx),
      intervalIntegral.integral_mul_const, integral_inv h0, one_div, Real.log_inv]

variable {n : ℕ}

theorem rank_identity (A : System n) (hn : 0 < n) (hX : ∀ i, Offer (A.X i))
    (Z : Fn) (hZ : Measurable Z) (hb : ∃ K, ∀ x ∈ unit, |Z x| ≤ K) :
    (∑ i, ∫ t in (0:ℝ)..1, ∫ u in (1-A.ρ i t)..1, Z (t*u)) =
        ∫ r in (0:ℝ)..1, -log r * Z r := by
  have hm := meas_average hZ
  have hb' : ∃ K, ∀ x ∈ unit, |average Z x| ≤ K := by
    obtain ⟨K, hK⟩ := hb
    exact ⟨K, bound_average hK⟩
  simp_rw [fun i => label_integral A hX i Z hZ hb]
  rw [← integrate_rank A hn hX _ hm hb',
    ← integral_map (meas_rank A hX).aemeasurable hm.aestronglyMeasurable, law A hn hX,
    average_integral Z hZ hb]

end Sharp.Windows.Key
