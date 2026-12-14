module

public import ProphetSecretary.Proofs.Games.MomentLabelKernel
public import ProphetSecretary.Proofs.Games.CalPrior
import all ProphetSecretary.Proofs.Games.ProphetLabel
import Mathlib.Tactic.Linarith

/-! The lower draw y from a label's law lies in its support almost
surely. Calibration compares the trial gains at u and min(y,u).
Refreshing that label then gives the prophet's shortfall at u. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Sharp.Cloud Topology
namespace Sharp.PS.Moment
open Game

variable {E : Normal} {G : Game} {i : ℕ} {u y B : ℝ}

theorem excess_refresh (hb : G.bounded B) (hi : i ∈ G.active) (u : ℝ) :
    G.excess 0 u = ∫ y, G.excess (i+1) u - G.excess (i+1) (min y u) ∂G.law i := by
  have := sample_prob hb
  have := (hb.2.2.1 i hi).1.1
  have hm : MeasurePreserving (fun z => refresh i z.1 z.2)
      ((uniform.prod (G.law i)).prod G.sample) G.sample := by
    simpa only [clocks,ite_eq_left hi] using refresh_map hb i
  have hf : Measurable (fun w => pos (u-G.M w)) :=
    (measurable_const.sub G.measurable_M).max measurable_const
  have he (p : ℝ × ℝ) :
      (∫ w, pos (u-G.M (refresh i p w)) ∂G.sample) =
        G.excess (i+1) u - G.excess (i+1) (min p.2 u) := by
    rw [excess,excess,← integral_sub (Prophet.improvement_integrable hb i _)
      (Prophet.improvement_integrable hb i _)]
    apply integral_congr_ae
    filter_upwards [Prophet.rival_bounds hb i] with w hw
    have H := Prophet.refresh_events hi (G.law i) p w
    rw [show G.change i (G.law i) = G by simp [change]] at H
    rw [M,H,maximum,image_insert_eq,insert_comm,csSup_insert hw.1 (insert_nonempty _ _)]
    change pos (u-max p.2 ((G.without (i+1)).M w)) = _
    rw [← Prophet.rivals_eq,shortfall_sub]
  rw [excess_zero,← integral_pull hm hf]
  refine (integral_prod _ (hm.integrable_comp_of_integrable (integrable_shortfall hb u))).trans ?_
  change (∫ p, ∫ w, pos (u-G.M (refresh i p w)) ∂G.sample ∂uniform.prod (G.law i)) = _
  simp only [he]
  exact integral_pull measurePreserving_snd (measurable_const.sub
    ((Prophet.excess_meas hb i).comp (measurable_id.min measurable_const)))

private theorem part_diff (hb : G.bounded B) (h0 : G.bonus = 0)
    (j : ℕ) (hu : 0 ≤ u) (y : ℝ) :
    part G j (fun v => pos (u-max y v)) = G.A j u - G.A j (min y u) := by
  have hk (t : ℝ) (ht : t ≤ u) (v : ℝ) (hv : 0 ≤ v) : |pos (t-v)| ≤ u := by
    rw [abs_of_nonneg (show 0 ≤ pos _ from le_max_right _ _)]
    exact max_le ((sub_le_self _ hv).trans ht) hu
  simp only [shortfall_sub,← part_pos,part]
  exact Trial.pay_sub hb hb h0 hb h0 j (by unfold pos; fun_prop) (by unfold pos; fun_prop)
    (hk u le_rfl) (hk _ (min_le_right _ _))

theorem part_avg (hb : G.bounded B) (h0 : G.bonus = 0)
    (hi : i ∈ G.active) (hu : 0 ≤ u) :
    part G (i+1) (avgShort (G.law i) u) =
      ∫ y, G.A (i+1) u - G.A (i+1) (min y u) ∂G.law i := by
  have := (hb.2.2.1 i hi).1.1
  let g (y v : ℝ) := pos (u-max y v)
  have hm : Measurable (Function.uncurry g) :=
    (measurable_const.sub (measurable_fst.max measurable_snd)).max measurable_const
  have hk (y : ℝ) (v : ℝ) (hv : 0 ≤ v) : |g y v| ≤ u := by
    rw [abs_of_nonneg (show 0 ≤ g _ _ from le_max_right _ _)]
    exact max_le (sub_le_self _ (hv.trans (le_max_right _ _))) hu
  refine (part_integral hb h0 (i+1) hm hu (.of_forall hk) (μ := G.law i)).trans ?_
  exact integral_congr_ae (.of_forall fun y => part_diff hb h0 (i+1) hu y)

theorem part_avg_lower (hE : E.valid) (hi : i ∈ E.G.active) (hu : 0 ≤ u) :
    c * E.G.excess 0 u ≤ part E.G (i+1) (avgShort (E.G.law i) u) := by
  have hb := hE.2.2.2.1
  have h0 := hE.1.1.2.1
  have ho := (hb.2.2.1 i hi).1
  have := ho.1
  have ht (f : ℝ → ℝ) (hf : Continuous f) :
      Integrable (fun y => f u-f (min y u)) (E.G.law i) := by
    obtain ⟨K,hK⟩ := (show IsCompact (Icc 0 u) from isCompact_Icc).exists_bound_of_continuousOn
      hf.continuousOn
    refine (integrable_const _).sub (Integrable.of_bound
      (hf.measurable.comp (measurable_id.min measurable_const)).aestronglyMeasurable K ?_)
    filter_upwards [ho.2.1] with y hy
    exact hK _ ⟨le_min hy hu,min_le_right _ _⟩
  have hc : Continuous (E.G.A (i+1)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (Cal.A_deriv hb h0 hE.1.2.1 (i+1) t).continuousAt
  rw [excess_refresh hb hi,part_avg hb h0 hi hu,← integral_const_mul]
  refine integral_mono_ae ((ht _ (Cal.excess_continuous hb (i+1))).const_mul c)
    (ht _ hc) ?_
  filter_upwards [Cal.support_ae (E.G.law i)] with y hy
  rcases le_total u y with huy|hyu
  · simp [min_eq_right huy]
  rw [min_eq_left hyu,mul_sub]
  have hl := hE.2.2.2.2.2.1.1 i hi
  have hh := (hl.2.1 y hy).trans_le (hl.1 u hu)
  unfold gap at hh
  linarith only [hh]

end Sharp.PS.Moment
