module

public import ProphetSecretary.Windows
public import Mathlib.MeasureTheory.Integral.Prod

/-! Percentiles in the proof of win:rank, including atoms and unbounded laws.
We work on the open interval since the infimum in the definition of the quantile
at 1 may be over an empty set. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Percentile

scoped instance : IsProbabilityMeasure uniform := by
  constructor
  simp [uniform, Real.volume_Ioc]

scoped instance : NullSingletonClass uniform := by
  unfold uniform
  infer_instance

lemma ae_open : ∀ᵐ u ∂uniform, u ∈ Ioo (0 : ℝ) 1 := by
  unfold uniform
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact ae_restrict_mem measurableSet_Ioo

lemma uniform_Iic (u : ℝ) : uniform.real (Iic u) = max (min 1 u) 0 := by
  rw [uniform, measureReal_restrict_apply measurableSet_Iic, inter_comm,
    Ioc_inter_Iic, volume_real_Ioc, sub_zero]

lemma uniform_Iic_unit {u : ℝ} (hu : u ∈ unit) : uniform.real (Iic u) = u := by
  rw [uniform_Iic, min_eq_right hu.2, max_eq_left hu.1]

/-- Dominated convergence applied to distribution functions. For right limits
the horizontal coordinate can have an atom. -/
lemma tendsto_cumulative (μ : Law) [IsFiniteMeasure μ] {x : ℝ} {l : Filter ℝ}
    [l.IsCountablyGenerated] (hl : l ≤ 𝓝 x)
    (h : (∀ᶠ y in l, x ≤ y) ∨ μ {x} = 0) :
    Tendsto (fun y => μ.real (Iic y)) l (𝓝 (μ.real (Iic x))) := by
  simp_rw [← integral_indicator_one measurableSet_Iic]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun y => (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable)
    (Eventually.of_forall fun y => ae_of_all _ fun a => ?_) (integrable_const _) ?_
  · simp only [indicator, Pi.one_apply]
    split <;> simp
  have hx : ∀ᵐ a ∂μ, (∀ᶠ y in l, x ≤ y) ∨ a ≠ x := by
    rcases h with h | h
    · exact ae_of_all _ fun _ => .inl h
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with a ha using .inr ha
  filter_upwards [hx] with a ha
  apply tendsto_const_nhds.congr'
  rcases lt_trichotomy a x with hax | rfl | hxa
  · filter_upwards [(eventually_gt_nhds hax).filter_mono hl] with y hy
    simp [hax.le, hy.le]
  · filter_upwards [ha.resolve_right (not_not.mpr rfl)] with y hy
    simp [hy]
  · filter_upwards [(eventually_lt_nhds hxa).filter_mono hl] with y hy
    simp [hxa.not_ge, hy.not_ge]

variable {μ : Law} [IsProbabilityMeasure μ]

lemma quantile_spec {u : ℝ} (hu : u < 1) :
    0 ≤ quantile μ u ∧ u ≤ μ.real (Iic (quantile μ u)) := by
  let S := {x : ℝ | 0 ≤ x ∧ u ≤ μ.real (Iic x)}
  have hlim : Tendsto (fun x => μ.real (Iic x)) atTop (𝓝 1) := by
    simpa [Function.comp_def, measureReal_def] using
      (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_Iic_atTop μ)
  have hS : S.Nonempty := by
    obtain ⟨x, hx, hx'⟩ := ((eventually_ge_atTop (0 : ℝ)).and (hlim.eventually (lt_mem_nhds hu))).exists
    exact ⟨x, hx, hx'.le⟩
  have hb : BddBelow S := ⟨0, fun _ hx => hx.1⟩
  have : (𝓝[S] (sInf S)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (csInf_mem_closure hS hb)
  refine ⟨le_csInf hS fun _ hx => hx.1, ?_⟩
  change u ≤ μ.real (Iic (sInf S))
  have hs : ∀ᶠ y in 𝓝[S] (sInf S), y ∈ S := self_mem_nhdsWithin
  exact ge_of_tendsto (tendsto_cumulative μ nhdsWithin_le_nhds
    (.inl (hs.mono fun _ hy => csInf_le hb hy))) (hs.mono fun _ hy => hy.2)

lemma quantile_le {x u : ℝ} (hu : u < 1) :
    quantile μ u ≤ x ↔ 0 ≤ x ∧ u ≤ μ.real (Iic x) := by
  obtain ⟨h0, h⟩ := quantile_spec (μ := μ) hu
  exact ⟨fun hx => ⟨h0.trans hx, h.trans (measureReal_mono (Iic_subset_Iic.mpr hx))⟩,
    fun hx => csInf_le ⟨0, fun _ hy => hy.1⟩ hx⟩

lemma monotone_quantile : MonotoneOn (quantile μ) (Iio 1) := by
  intro u hu v hv huv
  exact (quantile_le hu).mpr ⟨(quantile_spec hv).1, huv.trans (quantile_spec hv).2⟩

lemma measurable_quantile : Measurable (quantile μ) := by
  apply measurable_of_measurable_on_compl_singleton 1
  apply measurable_of_Iic
  intro x
  let f := {u : ℝ | u ≠ 1}.domRestrict (quantile μ)
  have eq : f ⁻¹' Iic x =
      if 0 ≤ x then Subtype.val ⁻¹' (Iic (μ.real (Iic x)) ∪ Ioi 1) else ∅ := by
    ext ⟨u, hu⟩
    change u ≠ 1 at hu
    change quantile μ u ≤ x ↔ _
    rcases lt_or_gt_of_ne hu with h | h
    · rw [quantile_le h]
      split <;> simp_all [h.not_gt]
    · have hq : quantile μ u = 0 := by
        have hem : {y : ℝ | 0 ≤ y ∧ u ≤ μ.real (Iic y)} = ∅ :=
          eq_empty_of_forall_notMem fun y hy => h.not_ge (hy.2.trans measureReal_le_one)
        rw [quantile, hem, Real.sInf_empty]
      rw [hq]
      split <;> simp_all
  rw [show {u : ℝ | u ≠ 1}.domRestrict (quantile μ) = f from rfl, eq]
  split
  · exact (measurableSet_Iic.union measurableSet_Ioi).preimage measurable_subtype_coe
  · exact MeasurableSet.empty

lemma map_quantile (hnonneg : ∀ᵐ x ∂μ, 0 ≤ x) : uniform.map (quantile μ) = μ := by
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply measurable_quantile measurableSet_Iic]
  by_cases hx : 0 ≤ x
  · have eq : quantile μ ⁻¹' Iic x =ᵐ[uniform] Iic (μ.real (Iic x)) := by
      filter_upwards [ae_open] with u hu
      simpa [hx] using quantile_le (μ := μ) (x := x) hu.2
    rw [measure_congr eq, ← ofReal_measureReal (μ := uniform),
      uniform_Iic_unit ⟨measureReal_nonneg, measureReal_le_one⟩, ofReal_measureReal]
  · have hzero : μ (Iic x) = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hnonneg] with a ha using fun hax => hx (ha.trans hax)
    rw [hzero]
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ae_open] with u hu using fun h => hx ((quantile_le hu.2).mp h).1

end Sharp.Windows.Percentile
