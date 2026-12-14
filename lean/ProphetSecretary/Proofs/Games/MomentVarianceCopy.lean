module

public import ProphetSecretary.Proofs.Games.MomentVariancePair
public import ProphetSecretary.Proofs.Games.MomentLabelSquare
import Mathlib.Tactic.Linarith

/-! The variance of the prophet's shortfall as an integral over two
independent copies of the game, cap.tex:546–553. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Moment
open Game

private theorem drop_eq (h x y : ℝ) :
    drop h x y = pos (pos (h-x) - pos (h-y)) := by
  unfold drop pos
  rcases le_total x h with hx|hx
  · rw [max_eq_left (sub_nonneg.mpr hx)]
    rcases le_total y h with hy|hy
    · rw [min_eq_left hy,max_eq_left (sub_nonneg.mpr hy),sub_sub_sub_cancel_left]
    rw [min_eq_right hy,max_eq_right (sub_nonpos.mpr hy),sub_zero]
  · rw [max_eq_right (sub_nonpos.mpr hx),max_eq_right
      (sub_nonpos.mpr ((min_le_right y h).trans hx)),
      max_eq_right (sub_nonpos.mpr (le_max_right _ _))]

private theorem copy_int {G : Game} {B h : ℝ} (hb : G.bounded B) (hh : 0 ≤ h) :
    let μ := G.sample.map G.M
    (∫ x, streamJump μ h (G.M x) ∂G.sample) =
      2 * ∫ u in (0:ℝ)..h, prob G.sample (fun w => u < G.M w) * G.excess 0 u := by
  intro μ
  have := sample_prob hb
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff G.measurable_M.aemeasurable).mpr inferInstance
  have hn : ∀ᵐ y ∂μ, 0 ≤ y :=
    (ae_map_iff G.measurable_M.aemeasurable measurableSet_Ici).mpr (.of_forall G.M_nonneg)
  let f (x : Sample) (u : ℝ) := μ.real (Ioi u) * pos (u-G.M x)
  have hi : Integrable (Function.uncurry f) (G.sample.prod (volume.restrict (Ioc 0 h))) := by
    have htail : Antitone (fun u => μ.real (Ioi u)) :=
      fun _ _ he => measureReal_mono (Ioi_subset_Ioi he)
    have hm : Measurable (Function.uncurry f) := (htail.measurable.comp measurable_snd).mul
      ((measurable_snd.sub (G.measurable_M.comp measurable_fst)).max measurable_const)
    refine Integrable.of_bound hm.aestronglyMeasurable h ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
      with z hz
    change z.2 ∈ Ioc (0:ℝ) h at hz
    change ‖f z.1 z.2‖ ≤ h
    have hp : 0 ≤ pos (z.2-G.M z.1) := le_max_right _ _
    unfold f
    rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg hp)]
    exact (mul_le_of_le_one_left hp measureReal_le_one).trans
      (max_le ((sub_le_self _ (G.M_nonneg _)).trans hz.2) hh)
  have he (x : Sample) : streamJump μ h (G.M x) =
      2 * ∫ u in Ioc (0:ℝ) h, f x u := by
    rw [streamJump_int hn hh (G.M_nonneg x),intervalIntegral.integral_of_le hh]
  simp_rw [he]
  rw [integral_const_mul,integral_integral_swap hi,intervalIntegral.integral_of_le hh]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  have hu : μ.real (Ioi u) = prob G.sample (fun w => u < G.M w) := by
    rw [Measure.real,Measure.map_apply G.measurable_M measurableSet_Ioi]
    rfl
  unfold f
  rw [integral_const_mul,hu,excess,show G.rivals 0 = G.M by funext w; simp [rivals,M]]

theorem variance_identity {E : Normal} (hE : E.valid) {h : ℝ} (hh : 0 ≤ h) :
    2*(∫ u in (0:ℝ)..h, prob E.G.sample (fun w => u < E.G.M w) * E.G.excess 0 u) =
    (∫ w, pos (h-E.G.M w)^2 ∂E.G.sample) - (E.G.excess 0 h)^2 := by
  have hb := hE.2.2.2.1
  have := sample_prob hb
  let f (x : Sample) := pos (h-E.G.M x)
  have hm : Measurable f := (measurable_const.sub E.G.measurable_M).max measurable_const
  have hf : ∀ᵐ x ∂E.G.sample, |f x| ≤ h := by
    filter_upwards with x
    rw [abs_of_nonneg (show 0 ≤ f x from le_max_right _ _)]
    exact max_le (sub_le_self _ (E.G.M_nonneg x)) hh
  rw [← copy_int hb hh,excess,show E.G.rivals 0 = E.G.M by funext w; simp [rivals,M]]
  refine Eq.trans ?_ (pair_square hm hf)
  apply integral_congr_ae
  filter_upwards with x
  have hg : Measurable (fun y => drop h (E.G.M x) y ^ 2) := by
    unfold drop pos
    fun_prop
  rw [streamJump,integral_map E.G.measurable_M.aemeasurable hg.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun y => congrArg (fun t => t^2)
    (drop_eq h (E.G.M x) (E.G.M y)))

end Sharp.PS.Moment
