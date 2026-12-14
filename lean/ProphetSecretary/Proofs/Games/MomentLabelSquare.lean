module

public import ProphetSecretary.Proofs.Games.MomentVarianceData
import Mathlib.Tactic.Ring

/-! Integrated square of a shortfall increment. Integrating out the
upper draw first produces its strict tail probability. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Sharp.Cloud Topology
namespace Sharp.PS.Moment
open Game

variable {μ : Law} {h x y u v : ℝ}

theorem drop_int (hh : 0 ≤ h) (_hx : 0 ≤ x) (hv : 0 ≤ v) :
    drop h v x ^ 2 = 2 * ∫ u in (0:ℝ)..h, if u < x then pos (u-v) else 0 := by
  have he : (fun u => pos (u-v)) = (Ioi v).indicator (fun u => u-v) := by
    funext u
    by_cases hu : v < u
    · rw [indicator_of_mem (show u ∈ Ioi v from hu),pos,max_eq_left (sub_nonneg.mpr hu.le)]
    · rw [indicator_of_notMem (show u ∉ Ioi v from hu),pos,max_eq_right (sub_nonpos.mpr (le_of_not_gt hu))]
  rw [intervalIntegral.integral_of_le hh,← restrict_Ioo_eq_restrict_Ioc]
  change _ = 2 * ∫ u in Ioo (0:ℝ) h, (Iio x).indicator (fun z => pos (z-v)) u
  rw [setIntegral_indicator measurableSet_Iio,Ioo_inter_Iio,min_comm h x,he,
    setIntegral_indicator measurableSet_Ioi,Ioo_inter_Ioi,max_eq_right hv,drop]
  rcases le_total v (min x h) with hv'|hv'
  · rw [restrict_Ioo_eq_restrict_Ioc,← intervalIntegral.integral_of_le hv',
      intervalIntegral.integral_sub (f := fun z => z) (continuous_id.intervalIntegrable _ _)
        intervalIntegrable_const,integral_id,intervalIntegral.integral_const,
      smul_eq_mul,pos,max_eq_left (sub_nonneg.mpr hv')]
    ring
  · simp [Ioo_eq_empty_of_le hv',pos,max_eq_right (sub_nonpos.mpr hv')]

theorem streamJump_int [IsFiniteMeasure μ] (hn : ∀ᵐ x ∂μ, 0 ≤ x)
    (hh : 0 ≤ h) (hv : 0 ≤ v) :
    streamJump μ h v = 2 * ∫ u in (0:ℝ)..h, μ.real (Ioi u) * pos (u-v) := by
  let f (x u : ℝ) := if u < x then pos (u-v) else 0
  have hm : Measurable (Function.uncurry f) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      ((measurable_snd.sub measurable_const).max measurable_const) measurable_const
  have hi : Integrable (Function.uncurry f) (μ.prod (volume.restrict (Ioc 0 h))) := by
    refine Integrable.of_bound hm.aestronglyMeasurable h ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
      with z hz
    change z.2 ∈ Ioc (0:ℝ) h at hz
    dsimp [Function.uncurry,f]
    split
    · rw [abs_of_nonneg (show 0 ≤ pos _ from le_max_right _ _)]
      exact max_le ((sub_le_self _ hv).trans hz.2) hh
    · rwa [abs_zero]
  have he : streamJump μ h v = ∫ x, 2 * ∫ u in Ioc (0:ℝ) h, f x u ∂volume ∂μ := by
    refine integral_congr_ae (hn.mono fun x hx => ?_)
    dsimp only [f]
    rw [drop_int hh hx hv,intervalIntegral.integral_of_le hh]
  rw [he,integral_const_mul,integral_integral_swap hi,intervalIntegral.integral_of_le hh]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  exact (integral_indicator_const (pos (u-v)) measurableSet_Ioi).trans (smul_eq_mul _ _)

end Sharp.PS.Moment
