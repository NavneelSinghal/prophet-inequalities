module

public import ProphetSecretary.Proofs.Games.MassData
import ProphetSecretary.Proofs.Prices.EarlyMark
import ProphetSecretary.Proofs.Games.TrialCutoffClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The second estimate of cap:trial. Before the distinguished clock,
waiting for that offer gives a lower bound on the rejection price.
The loss is therefore bounded by the area of a triangle in the two clocks. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Mass
open Game Prices.Area

variable {E : Normal} {j : ℕ}

private def test (E : Normal) (j : ℕ) (D : Set (Sample × ℝ)) (z : Sample × ℝ) :=
  ind (E.G.H j z.2 z.1 ∧ E.G.W j (max 0 (min 1 z.2)) z.1 < E.a ∧ z ∈ D)

private def later : Set (Sample × ℝ) := {z | (z.1.1 0).1 < z.2}

private theorem test_integral (h : E.valid) (j : ℕ) {D : Set (Sample × ℝ)}
    (hd : MeasurableSet D) :
    Integrable (test E j D) (E.G.sample.prod uniform) ∧
    (∫ z, test E j D z ∂E.G.sample.prod uniform) =
      ∫ w, ∫ t in (0:ℝ)..1, ind (E.G.H j t w ∧ E.G.W j t w < E.a ∧ (w,t) ∈ D)
        ∂volume ∂E.G.sample := by
  have := sample_prob (bound h)
  have hz := h.1.1.2.1
  have hm : Measurable (test E j D) :=
    Measurable.ite ((measurableSet_setOfPred.mpr (measurable_H (bound h) hz j)).inter
      ((measurableSet_lt (measurable_W (bound h) hz j) measurable_const).inter hd))
        measurable_const measurable_const
  have hi : Integrable (test E j D) (E.G.sample.prod uniform) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun _ => ?_)
    unfold test ind
    split <;> simp
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with w
  rw [intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [test,W_clamp _ _ _ (Ioc_subset_Icc_self ht)]

private theorem window {r : ℝ} (hr : 0 ≤ r) :
    (∫ t, (Ioi (1-r)).indicator (fun u => 1-u) t ∂uniform) ≤ r^2/2 := by
  have h₀ : max 0 (1-r) ≤ 1 := max_le zero_le_one (sub_le_self _ hr)
  rw [integral_indicator measurableSet_Ioi,uniform,Measure.restrict_restrict measurableSet_Ioi,
    inter_comm,Ioc_inter_Ioi,← intervalIntegral.integral_of_le h₀,
    intervalIntegral.integral_sub (g := fun t => t) intervalIntegrable_const
      (continuous_id.intervalIntegrable _ _),intervalIntegral.integral_const,integral_id,
    smul_eq_mul]
  rcases le_total 0 (1-r) with hl | hl
  · rw [max_eq_right hl]
    exact le_of_eq (by ring)
  · rw [max_eq_left hl]
    nlinarith [sq_nonneg (r-1)]

private theorem prior (h : E.valid) (hj : j ∈ E.ordinary.indices) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) {w : Sample} (hw : t < (w.1 0).1)
    (hy : E.G.W j t w < E.a) :
    1 - 2*pos (E.a - ∫ y, y ∂E.D) < t := by
  have hs : 1-t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have hsub : (Trial.plus 1 ∅ : Set ℕ) ⊆ (E.G.without j).pending w t := by
    intro i hi
    have hi' : i = 0 := by simpa [Trial.plus] using hi
    subst i
    exact ⟨⟨active h,(Contact.index hj).2⟩,hw⟩
  have hh : (∫ y, y ∂E.D) + (1-t)/2 < E.a :=
    ((Prices.Early.price_ge (bound h) h.1.1.2.1 h.2.1 (active h) ∅ hs).trans
      (v_mono (bound h) hs hsub)).trans_lt hy
  linarith [show E.a - (∫ y, y ∂E.D) ≤ pos (E.a - ∫ y, y ∂E.D) from le_max_left _ _]

private theorem pointwise (h : E.valid) (hj : j ∈ E.ordinary.indices) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) {w : Sample} (hw : (w.1 0).1 ≠ t) :
    test E j univ (w,t) - test E j later (w,t) ≤
      (Ioi (1-2*pos (E.a - ∫ y, y ∂E.D))).indicator (fun _ =>
        (Ioi t).indicator (fun _ => (1:ℝ)) (w.1 0).1) t := by
  simp only [test,W_clamp _ _ _ ht,later,mem_ofPred_eq,mem_univ,and_true]
  rcases hw.lt_or_gt with he|he
  · simp only [he,and_true,sub_self]
    exact indicator_nonneg (fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _) _
  · simp only [he.not_gt,and_false,ind,ite_false,sub_zero,
      indicator_of_mem (show (w.1 0).1 ∈ Ioi t from he)]
    split
    next hy => rw [indicator_of_mem (show t ∈ Ioi _ from prior h hj ht he hy.2)]
    next => exact indicator_nonneg (fun _ _ => zero_le_one) _

private theorem fixed (h : E.valid) (hj : j ∈ E.ordinary.indices) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hi : Integrable (fun w =>
      test E j univ (w,t) - test E j later (w,t)) E.G.sample) :
    (∫ w, test E j univ (w,t) - test E j later (w,t) ∂E.G.sample) ≤
      (Ioi (1-2*pos (E.a - ∫ y, y ∂E.D))).indicator (fun u => 1-u) t := by
  have := ((bound h).2.2.1 0 (active h)).1.1
  have := sample_prob (bound h)
  have mp := measurePreserving_fst.comp (label_marginal (bound h) 0 (active h))
  have ha : ∀ᵐ w ∂E.G.sample, (w.1 0).1 ≠ t :=
    mp.quasiMeasurePreserving.ae (show ∀ᵐ u ∂uniform, u ≠ t by
      apply ae_restrict_of_ae
      simp [ae_iff])
  by_cases hu : t ∈ Ioi (1-2*pos (E.a - ∫ y, y ∂E.D))
  · have hm : Measurable ((Ioi t).indicator (1 : ℝ → ℝ)) :=
      measurable_const.indicator measurableSet_Ioi
    have hg : Integrable ((Ioi t).indicator (1 : ℝ → ℝ)) uniform :=
      (integrable_const _).indicator measurableSet_Ioi
    have he : uniform.real (Ioi t) = 1-t := by
      simpa only [sub_sub_cancel] using Cutoff.clock_prob
        (show 1-t ∈ Icc (0:ℝ) 1 from ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩)
    rw [indicator_of_mem hu,← he,← integral_indicator_one measurableSet_Ioi,
      ← integral_pull mp hm]
    refine integral_mono_ae hi (mp.integrable_comp_of_integrable hg) ?_
    filter_upwards [ha] with w hw
    have he := pointwise h hj ht hw
    rw [indicator_of_mem hu] at he
    exact he
  · rw [indicator_of_notMem hu]
    refine integral_nonpos_of_ae ?_
    filter_upwards [ha] with w hw
    have he := pointwise h hj ht hw
    rw [indicator_of_notMem hu] at he
    exact he

theorem before_mean (h : E.valid) (hj : j ∈ E.ordinary.indices) :
    E.G.R j E.a - 2*pos (E.a - ∫ y, y ∂E.D)^2 ≤ after E j := by
  have := sample_prob (bound h)
  have hl : MeasurableSet later :=
    measurableSet_lt ((measurable_pi_apply 0).comp measurable_fst.fst).fst measurable_snd
  obtain ⟨hi,he⟩ := test_integral h j MeasurableSet.univ
  obtain ⟨hi',he'⟩ := test_integral h j hl
  simp only [mem_univ,and_true] at he
  have he₂ : (∫ z, test E j later z ∂E.G.sample.prod uniform) = after E j := he'
  let r := 2*pos (E.a - ∫ y, y ∂E.D)
  have hr : 0 ≤ r := mul_nonneg zero_le_two (le_max_right _ _)
  have hwin : Integrable ((Ioi (1-r)).indicator (fun u => 1-u)) uniform :=
    ((integrable_const _).sub
      (show Integrable id uniform from continuous_id.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self)).indicator measurableSet_Ioi
  rw [sub_le_comm,R,← he,← he₂,← integral_sub hi hi',
    integral_prod_symm (fun z => test E j univ z - test E j later z) (hi.sub hi')]
  refine le_trans ?_ ((window hr).trans_eq (show r^2/2 = _ by unfold r; ring))
  refine integral_mono_ae (hi.sub hi').integral_prod_right hwin ?_
  have ht : ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  filter_upwards [ht,(hi.sub hi').prod_left_ae] with t ht ht'
  exact fixed h hj (Ioc_subset_Icc_self ht) ht'

private theorem mean_gap (h : E.valid) :
    pos (E.a - ∫ y, y ∂E.D) ≤ E.p * (E.a-E.d) := by
  have := D_prob h
  have hi : Integrable (fun y => y) E.D := ((bound h).2.2.1 0 (active h)).1.2.2
  have hh : E.d < E.a := d_lt h
  have hm : MeasurableSet ({E.d} : Set ℝ) := measurableSet_singleton _
  have hx : (∫ y, E.a-y ∂E.D) ≤
      ∫ y, ({E.d} : Set ℝ).indicator (fun _ => E.a-E.d) y ∂E.D := by
    refine integral_mono_ae ((integrable_const _).sub hi)
      ((integrable_const _).indicator hm) ?_
    filter_upwards [h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] with y hy
    rcases hy with rfl | hy
    · simp
    · rw [indicator_of_notMem (show y ∉ ({E.d} : Set ℝ) from (hh.trans hy.1).ne')]
      exact sub_nonpos.mpr hy.1.le
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul,
    integral_indicator hm,setIntegral_const,smul_eq_mul] at hx
  exact max_le hx (mul_nonneg measureReal_nonneg (sub_nonneg.mpr hh.le))

theorem before (h : E.valid) (hj : j ∈ E.ordinary.indices) :
    E.G.R j E.a - 2*E.p^2*(E.a-E.d)^2 ≤ after E j := by
  refine le_trans (sub_le_sub_left ?_ _) (before_mean h hj)
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) (mean_gap h) _) zero_le_two

end Sharp.PS.Mass
