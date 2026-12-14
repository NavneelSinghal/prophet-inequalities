module

public import ProphetSecretary.Proofs.Games.MomentLabelSquare
public import ProphetSecretary.Proofs.Games.MomentLabelPart
import Mathlib.Tactic.Linarith

/-! Average over two independent draws of a label. For the upper draw
we integrate the strict tail. The lower draw y simply increases the
comparison price from v to max y v. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Sharp.Cloud Topology
namespace Sharp.PS.Moment
open Game

variable {μ : Law} {h x y u v : ℝ}

theorem shortfall_sub (u y v : ℝ) :
    pos (u-max y v) = pos (u-v) - pos (min y u-v) := by
  unfold pos
  simp only [min_def,max_def]
  split_ifs <;> linarith

private theorem drop_sub (h v x y : ℝ) :
    pos (drop h v x-drop h v y) = drop h (max y v) x := by
  rw [drop,drop,drop,shortfall_sub]
  by_cases hy : y ≤ min x h
  · rw [min_eq_left (hy.trans (min_le_right _ _)),min_eq_left hy]
    exact max_eq_left (sub_nonneg.mpr (max_le_max (sub_le_sub_right hy v) le_rfl))
  · have hl := le_of_not_ge hy
    rw [min_eq_right hl,sub_self]
    have ht := le_min hl (min_le_right x h)
    exact max_eq_right (sub_nonpos.mpr (max_le_max (sub_le_sub_right ht v) le_rfl))

def avgShort (μ : Law) (u v : ℝ) := ∫ y, pos (u-max y v) ∂μ

theorem avgShort_meas [IsFiniteMeasure μ] : Measurable (Function.uncurry (avgShort μ)) := by
  have hm : Measurable (fun z : (ℝ × ℝ) × ℝ => pos (z.1.1-max z.2 z.1.2)) :=
    (measurable_fst.fst.sub (measurable_snd.max measurable_fst.snd)).max measurable_const
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem avgShort_le [IsProbabilityMeasure μ] (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |avgShort μ u v| ≤ u := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := u) (.of_forall fun y => ?_)).trans_eq (by simp)
  rw [Real.norm_of_nonneg (show 0 ≤ pos _ from le_max_right _ _)]
  exact max_le (sub_le_self _ (hv.trans (le_max_right _ _))) hu

theorem tailMeas [IsFiniteMeasure μ] : Measurable (fun u => μ.real (Ioi u)) :=
  (show Antitone (fun u => μ.real (Ioi u)) from
    fun _ _ hab => measureReal_mono (Ioi_subset_Ioi hab)).measurable

theorem tailBound (μ : Law) [IsProbabilityMeasure μ] (u : ℝ) :
    μ.real (Ioi u) ≤ 1 :=
  (measureReal_mono (subset_univ _)).trans_eq probReal_univ

theorem labelJump_int [IsProbabilityMeasure μ] (hn : ∀ᵐ x ∂μ, 0 ≤ x)
    (hh : 0 ≤ h) (hv : 0 ≤ v) :
    labelJump μ h v = 2 * ∫ u in (0:ℝ)..h, μ.real (Ioi u) * avgShort μ u v := by
  let f (x y : ℝ) := drop h (max y v) x ^ 2
  have hf : Integrable (Function.uncurry f) (μ.prod μ) := by
    have hc : Continuous (Function.uncurry f) := by unfold Function.uncurry f drop pos; fun_prop
    refine Integrable.of_bound hc.measurable.aestronglyMeasurable (h^2) (.of_forall fun z => ?_)
    change ‖drop h (max z.2 v) z.1 ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le
      ((sub_le_self _ (hv.trans (le_max_right _ _))).trans (min_le_right _ _)) hh) 2
  let g (y u : ℝ) := μ.real (Ioi u) * pos (u-max y v)
  have hg : Integrable (Function.uncurry g) (μ.prod (volume.restrict (Ioc 0 h))) := by
    have hm : Measurable (Function.uncurry g) :=
      (tailMeas.comp measurable_snd).mul
        ((measurable_snd.sub (measurable_fst.max measurable_const)).max measurable_const)
    refine Integrable.of_bound hm.aestronglyMeasurable h ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
      with z hz
    change z.2 ∈ Ioc (0:ℝ) h at hz
    change ‖μ.real (Ioi z.2) * pos (z.2-max z.1 v)‖ ≤ _
    have hp : 0 ≤ pos (z.2-max z.1 v) := le_max_right _ _
    rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg hp)]
    exact (mul_le_of_le_one_left hp (tailBound μ _)).trans
      (max_le ((sub_le_self _ (hv.trans (le_max_right _ _))).trans hz.2) hh)
  have he (y : ℝ) : (∫ x, f x y ∂μ) = 2 * ∫ u in Ioc (0:ℝ) h, g y u := by
    rw [← intervalIntegral.integral_of_le hh]
    exact streamJump_int hn hh (hv.trans (le_max_right _ _))
  simp only [labelJump,drop_sub]
  refine (integral_integral_swap hf).trans ?_
  simp only [he]
  rw [integral_const_mul,integral_integral_swap hg,intervalIntegral.integral_of_le hh]
  simp only [avgShort,g,integral_const_mul]

end Sharp.PS.Moment
