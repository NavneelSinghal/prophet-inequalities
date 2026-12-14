module

public import ProphetSecretary.Proofs.FO.ArrivalWinning
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-! Stieltjes integrals in free-order.tex lines 340–375. First prove a substitution
rule for an atomless finite measure, allowing flat parts of its distribution function.
Then apply Fubini to identify the density of each summand of T. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.FO.Arrival

variable {n : ℕ} {X : Family n} {a : Fin n → ℝ}


def cum (μ : Law) (x : ℝ) := μ.real (Icc 0 x)

theorem cum_cont (μ : Law) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    Continuous (cum μ) := by
  unfold cum
  simpa only [measureReal_restrict_apply measurableSet_Iic, Iic_inter_Ici] using
    cdf_cont (μ.restrict (Ici 0))

theorem cum_map (μ : Law) [IsFiniteMeasure μ] [NullSingletonClass μ]
    {r : ℝ} (hr : 0 ≤ r) :
    (μ.restrict (Icc 0 r)).map (cum μ) = volume.restrict (Ioc 0 (cum μ r)) := by
  have hc := cum_cont μ
  have hm : Monotone (cum μ) := fun _ _ h => measureReal_mono (Icc_subset_Icc_right h)
  have he : cum μ 0 = 0 := by simp [cum, Measure.real]
  have hi := intermediate_value_Icc hr hc.continuousOn
  rw [he] at hi
  refine Measure.ext_of_Iic _ _ fun y => ?_
  rw [Measure.map_apply hc.measurable measurableSet_Iic,
    Measure.restrict_apply (hc.measurable measurableSet_Iic),
    Measure.restrict_apply measurableSet_Iic, inter_comm (Iic y), Ioc_inter_Iic]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mp
  change μ.real _ = volume.real _
  rw [Real.volume_real_Ioc, sub_zero]
  let s := cum μ ⁻¹' Iic y ∩ Icc 0 r
  by_cases hy : y < 0
  · have hs : s = ∅ := eq_empty_of_forall_notMem fun x hx =>
      hy.not_ge (le_trans measureReal_nonneg hx.1)
    unfold s at hs
    rw [hs, measureReal_empty, max_eq_right (inf_le_right.trans hy.le)]
  have hy0 : 0 ≤ y := le_of_not_gt hy
  have h0 : 0 ≤ cum μ r := measureReal_nonneg
  rw [max_eq_left (le_inf h0 hy0)]
  apply le_antisymm
  · refine le_inf (measureReal_mono inter_subset_right) ?_
    apply le_of_forall_gt_imp_ge_of_dense
    intro z hz
    rcases le_total (cum μ r) z with h | h
    · exact (measureReal_mono inter_subset_right).trans h
    obtain ⟨x, _, hx⟩ := hi (show z ∈ Icc 0 (cum μ r) from ⟨hy0.trans hz.le, h⟩)
    refine le_trans (measureReal_mono ?_) hx.le
    intro w hw
    exact ⟨hw.2.1, le_of_not_gt fun h => hz.not_ge
      (hx.ge.trans ((hm h.le).trans hw.1))⟩
  · obtain ⟨x, hx, hx'⟩ := hi (show cum μ r ⊓ y ∈ Icc 0 (cum μ r) from
      ⟨le_inf h0 hy0, inf_le_left⟩)
    refine le_trans hx'.ge (measureReal_mono ?_)
    intro w hw
    exact ⟨(hm hw.2).trans (hx'.le.trans inf_le_right), hw.1, hw.2.trans hx.2⟩

theorem integral_cum (μ : Law) [IsFiniteMeasure μ] [NullSingletonClass μ]
    {r : ℝ} (hr : 0 ≤ r) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x in Icc 0 r, f (cum μ x) ∂μ) = ∫ y in (0:ℝ)..cum μ r, f y := by
  rw [intervalIntegral.integral_of_le (show 0 ≤ cum μ r from measureReal_nonneg),
    ← cum_map μ hr, integral_map (cum_cont μ).measurable.aemeasurable hf.aestronglyMeasurable]

def weighted (μ : Law) (w : ℝ → ℝ) := μ.withDensity fun x => ENNReal.ofReal (w x)

theorem weighted_finite {μ : Law} {w : ℝ → ℝ} (hi : Integrable w μ)
    (hn : 0 ≤ᵐ[μ] w) : IsFiniteMeasure (weighted μ w) := by
  constructor
  rw [weighted, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hn]
  exact ENNReal.ofReal_lt_top

theorem weighted_noAtoms (μ : Law) [NullSingletonClass μ] (w : ℝ → ℝ) :
    NullSingletonClass (weighted μ w) :=
  ⟨fun x => withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩

theorem weighted_cum {μ : Law} {w : ℝ → ℝ} (hi : Integrable w μ)
    (hn : 0 ≤ᵐ[μ] w) (r : ℝ) :
    cum (weighted μ w) r = ∫ x in Icc 0 r, w x ∂μ := by
  rw [cum, Measure.real, weighted, withDensity_apply _ measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_restrict_of_ae hn),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae hn))]

theorem weighted_integral {μ : Law} {w : ℝ → ℝ} (hm : Measurable w)
    (hn : 0 ≤ᵐ[μ] w) (f : ℝ → ℝ) :
    (∫ x, f x ∂weighted μ w) = ∫ x, w x * f x ∂μ := by
  rw [weighted, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hn] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul]

theorem weighted_setIntegral {μ : Law} {w : ℝ → ℝ} (hm : Measurable w)
    (hn : 0 ≤ᵐ[μ] w) (f : ℝ → ℝ) (s : Set ℝ) (hs : MeasurableSet s) :
    (∫ x in s, f x ∂weighted μ w) = ∫ x in s, w x * f x ∂μ := by
  rw [weighted, restrict_withDensity hs]
  exact weighted_integral hm (ae_restrict_of_ae hn) f

/-- Equation (T). Integrate the indicator of 0 < p < aᵢ u, with u ≤ r,
in either order. -/
theorem T_term (hX : Regular X) (ha : Speeds a) (i : Fin n) {r : ℝ} (hr : 0 ≤ r) :
    (∫ u in Icc 0 r, a i * u ∂dropLaw X a i) =
    Cᵢ X i (a i*r) - a i*r*πwin X i (a i*r) := by
  have := drop_prob hX ha i
  have ha' := ha.1 i
  have hb := mul_nonneg ha'.le hr
  let f := fun u p : ℝ => if p < a i * u then (1:ℝ) else 0
  have hi : Integrable (Function.uncurry f)
      (((dropLaw X a i).restrict (Icc 0 r)).prod (volume.restrict (Ioc 0 (a i*r)))) :=
    (integrable_const 1).indicator (measurableSet_lt measurable_snd
      (measurable_const.mul measurable_fst))
  have he : (∫ u in Icc 0 r, a i * u ∂dropLaw X a i) =
      ∫ u in Icc 0 r, ∫ p in Ioc 0 (a i*r), f u p ∂volume ∂dropLaw X a i := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    change a i*u = ∫ p in Ioc 0 (a i*r), (Iio (a i*u)).indicator (fun _ => (1:ℝ)) p
    have hs : Ioc 0 (a i*r) ∩ Iio (a i*u) = Ioo 0 (a i*u) :=
      Set.ext fun p => ⟨fun hp => ⟨hp.1.1,hp.2⟩, fun hp =>
        ⟨⟨hp.1,hp.2.le.trans (mul_le_mul_of_nonneg_left hu.2 ha'.le)⟩,hp.2⟩⟩
    rw [setIntegral_indicator measurableSet_Iio, hs, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioo, sub_zero, max_eq_left (mul_nonneg ha'.le hu.1)]
  rw [he, integral_integral_swap hi, Cᵢ, intervalIntegral.integral_of_le hb]
  have hi' := (pi_cont hX i).integrableOn_Icc (μ := volume) (a := 0) (b := a i*r)
  have hc : a i*r*πwin X i (a i*r) =
      ∫ _ in Ioc 0 (a i*r), πwin X i (a i*r) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, sub_zero, max_eq_left hb]
  rw [hc, ← integral_sub (hi'.mono_set Ioc_subset_Icc_self) (integrable_const _)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro p hp
  have hp0 : 0 ≤ p / a i := div_nonneg hp.1.le ha'.le
  have hpr : p / a i ≤ r := (div_le_iff₀ ha').mpr (by rw [mul_comm]; exact hp.2)
  have hf : (fun u => f u p) = (Ioi (p / a i)).indicator (fun _ => (1:ℝ)) := by
    funext u
    simp [f, indicator, div_lt_iff₀ ha', mul_comm]
  have hs : Icc 0 r ∩ Ioi (p/a i) = Ioi (p/a i) \ Ioi r := by
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_Ioi, Set.mem_sdiff, not_lt]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hp0.trans h.1.le,h.2⟩,h.1⟩⟩
  dsimp only
  rw [hf, setIntegral_indicator measurableSet_Ioi, hs, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_sdiff (Ioi_subset_Ioi hpr) measurableSet_Ioi, drop_tail hX ha, drop_tail hX ha,
    mul_div_cancel₀ _ ha'.ne']

end Sharp.FO.Arrival
