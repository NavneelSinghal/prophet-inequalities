module

public import ProphetSecretary.Proofs.Games.MomentVarianceCopy
public import ProphetSecretary.Proofs.Games.MomentLabelPart
public import ProphetSecretary.Proofs.Games.CalMinimum
public import ProphetSecretary.Proofs.Games.FirstReachLaw
import Mathlib.Tactic.Ring

/-! Integrating calibrated trial gains against the stream tail gives
a lower bound on the squared jumps at stream arrivals, cap.tex:529–545. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Moment
open Game

theorem stream_jump_lower {E : Normal} (hE : E.valid) {h : ℝ} (hh : 0 ≤ h) :
    2*c*(∫ u in (0:ℝ)..h, E.G.ν.real (Ioi u) * E.G.excess 0 u) ≤
      part E.G 0 (jumps E.G h 0) := by
  have hb := hE.2.2.2.1
  have h0 := hE.1.1.2.1
  have hf : E.G.finiteUnit := ⟨hE.1.1,hE.2.1,hE.2.2.1⟩
  have := show IsFiniteMeasure E.G.ν from ⟨(First.stream_pos hf).1⟩
  let g (u v : ℝ) := E.G.ν.real (Ioi u) * pos (u-v)
  have ht : Antitone (fun u => E.G.ν.real (Ioi u)) :=
    fun _ _ he => measureReal_mono (Ioi_subset_Ioi he)
  have hg : Measurable (Function.uncurry g) :=
    (ht.measurable.comp measurable_fst).mul
      ((measurable_fst.sub measurable_snd).max measurable_const)
  have hle : ∀ᵐ u ∂volume.restrict (Ioc 0 h), ∀ v ≥ 0, |g u v| ≤ E.G.ν.real univ * h := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu v hv
    have hp : 0 ≤ pos (u-v) := le_max_right _ _
    unfold g
    rw [abs_of_nonneg (mul_nonneg measureReal_nonneg hp)]
    exact mul_le_mul (measureReal_mono (subset_univ _))
      (max_le ((sub_le_self _ hv).trans hu.2) hh) hp measureReal_nonneg
  have he : part E.G 0 (jumps E.G h 0) =
      2 * ∫ u in Ioc (0:ℝ) h, E.G.ν.real (Ioi u) * E.G.A 0 u := by
    have hp : part E.G 0 (jumps E.G h 0) =
        part E.G 0 (fun v => 2 * ∫ u in Ioc (0:ℝ) h, g u v) := by
      apply part_congr hb h0
      intro v hv
      rw [jumps,streamJump_int (hb.2.2.2.1.mono fun _ hy => hy.1) hh hv,
        intervalIntegral.integral_of_le hh]
    rw [hp,part_const_mul,part_integral hb h0 0 hg (mul_nonneg measureReal_nonneg hh) hle]
    congr 1
    apply integral_congr_ae
    filter_upwards with u
    unfold g
    rw [part_const_mul,part_pos]
  have hi {f : ℝ → ℝ} (hc : Continuous f) :
      Integrable (fun u => E.G.ν.real (Ioi u) * f u) (volume.restrict (Ioc 0 h)) := by
    have hf' : IntegrableOn f (Ioc 0 h) := hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine Integrable.bdd_mul hf' ht.measurable.aestronglyMeasurable (c:=E.G.ν.real univ) ?_
    filter_upwards with u
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_mono (subset_univ _)
  have ha : Continuous (E.G.A 0) := continuous_iff_continuousAt.mpr fun x =>
    (Cal.A_deriv hb h0 hE.1.2.1 0 x).continuousAt
  rw [he,intervalIntegral.integral_of_le hh,mul_assoc,← integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  refine integral_mono_ae ((hi (Cal.excess_continuous hb 0)).const_mul _) (hi ha) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hc : E.G.calibrated := hE.2.2.2.2.2.1
  have hu' : c * E.G.excess 0 u ≤ E.G.A 0 u := sub_nonneg.mp (hc.2.1 u hu.1.le).1
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hu' measureReal_nonneg

end Sharp.PS.Moment
