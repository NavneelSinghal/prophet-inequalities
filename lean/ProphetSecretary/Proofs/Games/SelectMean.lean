module

public import ProphetSecretary.Games
import Mathlib.MeasureTheory.Integral.Layercake

/-! The integral of the expected count recovers the sum of all mark means. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology

namespace Sharp.PS.Select

private theorem mean_layer {μ : Law} (h : ∀ᵐ x ∂μ, x ∈ Icc 0 c) :
    (∫⁻ t in Ioc 0 c, μ (Ioi t)) = ∫⁻ x, ENNReal.ofReal x ∂μ := by
  have hn : 0 ≤ᵐ[μ] (id : ℝ → ℝ) := h.mono fun _ hx => hx.1
  rw [lintegral_eq_lintegral_meas_lt (f := fun x => x) μ hn measurable_id.aemeasurable]
  have hi := lintegral_indicator (μ := volume.restrict (Ioi 0))
    (measurableSet_Ioc (a := 0) (b := c)) (fun t => μ (Ioi t))
  rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr Ioc_subset_Ioi_self] at hi
  rw [← hi]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change (Ioc 0 c).indicator (fun t => μ (Ioi t)) t = μ (Ioi t)
  by_cases hc : t ≤ c
  · exact indicator_of_mem (show t ∈ Ioc 0 c from ⟨ht,hc⟩) _
  · rw [indicator_of_notMem (show t ∉ Ioc 0 c from fun hm => hc hm.2)]
    exact (measure_mono_null (show Ioi t ⊆ {x | ¬ x ∈ Icc 0 c} from
      fun _ hx hm => hc (le_trans (le_of_lt hx) hm.2))
      (ae_iff.mp h)).symm

private theorem count_decomp {G : Game} (h : G.bounded c) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (G.count t) =
      G.ν (Ioi t) + ∑' i : G.active, G.law i (Ioi t) := by
  rw [Game.count,measureReal_def,ENNReal.ofReal_toReal (h.2.2.2.2.2 t ht).ne,
    Game.intensity,add_apply,Measure.sum_apply _ measurableSet_Ioi,
    tsum_subtype G.active (fun i => G.law i (Ioi t))]
  congr 1
  refine tsum_congr fun i => ?_
  by_cases hi : i ∈ G.active
  · simp [hi,Measure.restrict_apply measurableSet_Ioi,inter_eq_left.mpr (Ioi_subset_Ioi ht.le)]
  · simp [hi]

theorem mean_identity {G : Game} (h : G.bounded c) (hi : IntegrableOn G.count (Ioc 0 c)) :
    Summable (fun i : G.active => ∫ x, x ∂G.law i) ∧ Integrable id G.ν ∧
    (∑' i : G.active, ∫ x, x ∂G.law i) + (∫ x, x ∂G.ν) = ∫ x in (0:ℝ)..c, G.count x := by
  have hm (μ : Law) : Measurable (fun t => μ (Ioi t)) :=
    Antitone.measurable fun _ _ hab => measure_mono (Ioi_subset_Ioi hab)
  have hl (i : G.active) : ∀ᵐ x ∂G.law i, x ∈ Icc 0 c :=
    (h.2.2.1 i i.2).1.2.1.and (h.2.2.1 i i.2).2
  have he : (∫⁻ t in Ioc 0 c, ENNReal.ofReal (G.count t)) =
      (∫⁻ x, ENNReal.ofReal x ∂G.ν) + ∑' i : G.active, ∫⁻ x, ENNReal.ofReal x ∂G.law i := by
    calc
      _ = ∫⁻ t in Ioc 0 c, G.ν (Ioi t) + ∑' i : G.active, G.law i (Ioi t) :=
        setLIntegral_congr_fun measurableSet_Ioc (fun _ ht => count_decomp h ht.1)
      _ = _ := by
        rw [lintegral_add_left (hm _),lintegral_tsum (fun i : G.active => (hm (G.law i)).aemeasurable),
          mean_layer h.2.2.2.1]
        exact congrArg (_ + ·) (tsum_congr fun i => mean_layer (hl i))
  have hi' : Integrable G.count (volume.restrict (Ioc 0 c)) := hi
  obtain ⟨hs,ht⟩ := ENNReal.add_lt_top.mp (he ▸ hi'.lintegral_lt_top :
    (∫⁻ x, ENNReal.ofReal x ∂G.ν) + (∑' i : G.active, ∫⁻ x, ENNReal.ofReal x ∂G.law i) < ⊤)
  have hn : 0 ≤ᵐ[G.ν] (id : ℝ → ℝ) := h.2.2.2.1.mono fun _ hx => hx.1
  have hn' : 0 ≤ᵐ[volume.restrict (Ioc 0 c)] G.count := .of_forall fun _ => ENNReal.toReal_nonneg
  have heq (i : G.active) : (∫ x, x ∂G.law i) = (∫⁻ x, ENNReal.ofReal x ∂G.law i).toReal :=
    integral_eq_lintegral_of_nonneg_ae (f := id) (h.2.2.1 i i.2).1.2.1
      measurable_id.aestronglyMeasurable
  simp_rw [heq]
  refine ⟨ENNReal.summable_toReal ht.ne,
    ⟨measurable_id.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr hs⟩,?_⟩
  rw [intervalIntegral.integral_of_le h.1,
    integral_eq_lintegral_of_nonneg_ae hn' hi'.aestronglyMeasurable,he,
    ENNReal.toReal_add hs.ne ht.ne,ENNReal.tsum_toReal_eq
      (f := fun i : G.active => ∫⁻ x, ENNReal.ofReal x ∂G.law i)
      (fun i : G.active => (h.2.2.1 i i.2).1.2.2.lintegral_lt_top.ne),add_comm]
  exact congrArg (· + _) (integral_eq_lintegral_of_nonneg_ae hn measurable_id.aestronglyMeasurable)

end Sharp.PS.Select
