module

public import ProphetSecretary.Proofs.Games.MomentLabelCal
import Mathlib.Tactic.Ring

/-! cap.tex:504–532. After integrating the squared difference of the
two shortfalls, calibration gives the lower bound for each level u.
The two possible orders of the draws are accounted for by labelJump
using the positive part of the difference. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Sharp.Cloud Topology
namespace Sharp.PS.Moment
open Game

theorem label_jump_lower {E : Normal} (hE : E.valid) {h : ℝ} (hh : 0 ≤ h)
    {i : ℕ} (hi : i ∈ E.G.active) :
    2*c*(∫ u in (0:ℝ)..h, (E.G.law i).real (Ioi u) * E.G.excess 0 u) ≤
      part E.G (i+1) (jumps E.G h (i+1)) := by
  have hb := hE.2.2.2.1
  have h0 := hE.1.1.2.1
  let μ := E.G.law i
  have ho : Offer μ := (hb.2.2.1 i hi).1
  have := ho.1
  let g (u v : ℝ) := μ.real (Ioi u) * avgShort μ u v
  have hm : Measurable (Function.uncurry g) :=
    ((tailMeas (μ := μ)).comp measurable_fst).mul avgShort_meas
  have hl : ∀ᵐ u ∂volume.restrict (Ioc (0:ℝ) h), ∀ v ≥ 0, |g u v| ≤ h := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu v hv
    unfold g
    rw [abs_mul,abs_of_nonneg measureReal_nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) (tailBound μ u)).trans
      ((avgShort_le hu.1.le hv).trans hu.2)
  obtain ⟨hg,he⟩ := part_integral_pair hb h0 (i+1) hm hh hl
  have hp : part E.G (i+1) (jumps E.G h (i+1)) =
      2 * ∫ u in Ioc (0:ℝ) h, part E.G (i+1) (g u) := by
    rw [← he,← part_const_mul]
    refine part_congr hb h0 _ fun v hv => ?_
    dsimp only [jumps,g]
    rw [labelJump_int ho.2.1 hh hv,intervalIntegral.integral_of_le hh]
  have ha : Antitone (fun u => μ.real (Ioi u)) :=
    fun _ _ hab => measureReal_mono (Ioi_subset_Ioi hab)
  have ht : IntegrableOn (fun u => μ.real (Ioi u) * E.G.excess 0 u) (Ioc (0:ℝ) h) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hh]
    exact ha.intervalIntegrable.mul_continuousOn (continuous_excess hb).continuousOn
  rw [hp,mul_assoc,intervalIntegral.integral_of_le hh,← integral_const_mul]
  refine mul_le_mul_of_nonneg_left (integral_mono_ae (ht.const_mul c) hg ?_) (by norm_num)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  change c * (μ.real (Ioi u) * E.G.excess 0 u) ≤ part E.G (i+1) (g u)
  unfold g
  rw [mul_left_comm,part_const_mul]
  exact mul_le_mul_of_nonneg_left (part_avg_lower hE hi hu.1.le) measureReal_nonneg

end Sharp.PS.Moment
