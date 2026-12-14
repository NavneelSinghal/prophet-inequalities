module

public import ProphetSecretary.Proofs.IID.BellmanPlan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The two Bellman primitives in elapsed time. Before the anchor, use
`w(s(1-t))/s` directly to avoid differentiating the quotient at expiry. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.IID.Ranked

variable {I : Ranked} {v w : ℝ → ℝ} {s a b t : ℝ} (h : I.equations v w) (hs : s ∈ Ioc (0:ℝ) 1)

private lemma rem_cont (s : ℝ) : Continuous (fun t => s*(1-t)) :=
  continuous_const.mul (continuous_const.sub continuous_id')

private lemma rem_deriv (s t : ℝ) : HasDerivAt (fun z => s*(1-z)) (-s) t := by
  simpa only [mul_neg,mul_one] using (((hasDerivAt_id' t).const_sub 1).const_mul s)

private lemma scaled_gain (I : Ranked) (hs : s ∈ Ioc (0:ℝ) 1) (r : ℝ) :
    (∫ y, pos (y-r) ∂I.μ s) = s * ∫ z, pos (I.x z-r) ∂I.ranks := by
  rw [μ, integral_smul_measure, ENNReal.toReal_ofReal hs.1.le, smul_eq_mul, ν,
    integral_map I.measurable.aemeasurable
      (show AEStronglyMeasurable (fun y : ℝ => pos (y-r)) I.ν from
        ((continuous_id'.sub continuous_const).sup continuous_const).aestronglyMeasurable)]

include h hs

theorem vt_cont : ContinuousOn (vt v s) (Icc 0 1) :=
  (I.cont h).1.comp (rem_cont s).continuousOn (fun _ => rem_mem hs)

theorem ut_cont : ContinuousOn (I.ut w s) (Icc 0 1) := by
  let u (r : ℝ) := if r = 0 then I.d else w r/r
  have hc : ContinuousOn u (Icc 0 1) := by
    intro x hx
    by_cases hz : x = 0
    · subst x
      apply ContinuousWithinAt.mono _ Icc_subset_Ici_self
      rw [← continuousWithinAt_Ioi_iff_Ici]
      change Tendsto u _ (𝓝 (u 0))
      rw [show u 0 = I.d by simp [u]]
      apply (I.at_zero h).congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (ite_eq_right (show 0 < y from hy).ne').symm
    · have hcont := ((I.cont h).2 x hx).div continuousWithinAt_id hz
      apply hcont.congr_of_eventuallyEq
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hz)] with y hy
        exact ite_eq_right hy
      · exact ite_eq_right hz
  exact hc.comp (rem_cont s).continuousOn (fun _ => rem_mem hs)

private lemma gain_cont_u : ContinuousOn (fun t => ∫ y, pos (y-I.ut w s t) ∂I.μ s) (Icc 0 1) :=
  (PS.Flow.gain_cont _ (I.int_μ s)).comp_continuousOn (ut_cont h hs)

theorem K_cont : ContinuousOn (I.K w s) (Icc 0 1) := by
  have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume)
    (a := 0) (b := 1) (f := fun t => ∫ y, pos (y-I.ut w s t) ∂I.μ s)
    (by rw [uIcc_of_le zero_le_one]; exact (gain_cont_u h hs).integrableOn_Icc)
  rw [uIcc_of_le zero_le_one] at hc
  exact hc

private lemma K_deriv (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (I.K w s) (∫ y, pos (y-I.ut w s t) ∂I.μ s) t := by
  have hc := gain_cont_u h hs
  exact intervalIntegral.integral_hasDerivAt_right
    ((hc.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
    ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ ht)
    (hc.continuousAt (Icc_mem_nhds ht.1 ht.2))

private lemma vt_deriv (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (vt v s) (-(∫ y, pos (y-vt v s t) ∂I.μ s)) t := by
  have H := (h.2.2 _ (rem_mem hs (Ioo_subset_Icc_self ht))).1.comp_hasDerivAt t
    (rem_deriv s t) (by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with z hz
      exact rem_mem hs hz)
  rw [scaled_gain I hs, mul_comm,← mul_neg]
  exact H

theorem vt_change (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    vt v s a - vt v s b = ∫ z in a..b, (∫ y, pos (y-vt v s z) ∂I.μ s) := by
  have hv := vt_cont h hs
  have hc := (PS.Flow.gain_cont _ (I.int_μ s)).comp_continuousOn hv
  have H (x) (hx : x ∈ Icc (0:ℝ) 1) :
      (∫ z in (0:ℝ)..x, PS.Flow.gain (I.μ s) (vt v s z)) = vt v s 0 - vt v s x := by
    have sub := Icc_subset_Icc (le_refl (0:ℝ)) hx.2
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 (hv.mono sub)
      (fun z hz => vt_deriv h hs ⟨hz.1,hz.2.trans_le hx.2⟩)
      (((hc.mono sub).intervalIntegrable_of_Icc hx.1).neg)
    change (∫ z in (0:ℝ)..x, -PS.Flow.gain (I.μ s) (vt v s z)) = _ at he
    rw [intervalIntegral.integral_neg] at he
    linarith
  have hi (x) (hx : x ∈ Icc (0:ℝ) 1) : IntervalIntegrable
      (fun z => PS.Flow.gain (I.μ s) (vt v s z)) volume 0 x :=
    (hc.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1
  change _ = ∫ z in a..b, PS.Flow.gain (I.μ s) (vt v s z)
  rw [← intervalIntegral.integral_interval_sub_left (hi b hb) (hi a ha),H a ha,H b hb]
  ring

private lemma budget_deriv (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun z => w (s*(1-z))/s + (1-z)*I.K w s z)
      (-(max I.d (vt v s t) + I.K w s t)) t := by
  have H := (h.2.2 _ (rem_mem hs (Ioo_subset_Icc_self ht))).2.comp_hasDerivAt t
    (rem_deriv s t) (by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with z hz
      exact rem_mem hs hz)
  have hc := (H.div_const s).add (((hasDerivAt_id' t).const_sub 1).mul (K_deriv h hs ht))
  have hr := mul_pos hs.1 (sub_pos.mpr ht.2)
  have he : (∫ z, pos (s*(1-t)*I.x z - w (s*(1-t))) ∂I.ranks) =
      (1-t)*(∫ y, pos (y-I.ut w s t) ∂I.μ s) := by
    rw [scaled_gain I hs,← mul_assoc,mul_comm (1-t),← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    dsimp [ut]
    rw [ite_eq_right hr.ne',pos,pos,mul_max_of_nonneg _ _ hr.le,mul_zero,
      mul_sub (s*(1-t)),mul_div_cancel₀ _ hr.ne']
  rw [he] at hc
  refine hc.congr_deriv ?_
  dsimp [vt]
  have hs' := hs.1
  field_simp
  ring

theorem budget_eq (ha : a ∈ Icc (0:ℝ) 1) :
    (∫ t, I.budget v w s a t ∂uniform) = w s/s := by
  let F z := w (s*(1-z))/s + (1-z)*I.K w s z
  let B z := max I.d (vt v s z) + I.K w s z
  have hw := (I.cont h).2.comp (rem_cont s).continuousOn (fun _ => rem_mem hs)
  have hF : ContinuousOn F (Icc 0 1) :=
    (hw.div_const s).add ((continuousOn_const.sub (continuousOn_id' _)).mul (K_cont h hs))
  have hB : ContinuousOn B (Icc 0 1) :=
    (continuousOn_const.sup (vt_cont h hs)).add (K_cont h hs)
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) ha.2
  have hi := (hB.mono sub).intervalIntegrable_of_Icc (μ := volume) ha.1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.1 (hF.mono sub)
    (fun z hz => budget_deriv h hs ⟨hz.1,hz.2.trans_le ha.2⟩) hi.neg
  change (∫ z in (0:ℝ)..a, -B z) = _ at he
  rw [intervalIntegral.integral_neg] at he
  have he₀ : F 0 = w s/s := by simp [F,K,cost]
  have he₁ : F a = (1-a)*(I.ut w s a + I.K w s a) := by
    rcases ha.2.eq_or_lt with rfl|ha'
    · simp [F,h.2.1]
    have hr := mul_pos hs.1 (sub_pos.mpr ha')
    dsimp [F,ut]
    rw [ite_eq_right hr.ne']
    have hs' := hs.1
    field_simp
  have left : (I.budget v w s a) =ᵐ[volume.restrict (uIoc 0 a)] B := by
    rw [uIoc_of_le ha.1]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact ite_eq_right ht.2.not_gt
  let C := I.ut w s a + I.K w s a
  have right : (I.budget v w s a) =ᵐ[volume.restrict (uIoc a 1)] fun _ => C := by
    rw [uIoc_of_le ha.2]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact ite_eq_left ht.1
  rw [uniform,← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (hi.congr_ae left.symm)
      ((intervalIntegrable_const (c := C)).congr_ae right.symm),
    intervalIntegral.integral_congr_ae_restrict left,
    intervalIntegral.integral_congr_ae_restrict right,intervalIntegral.integral_const,smul_eq_mul]
  change _ + (1-a)*(I.ut w s a + I.K w s a) = _
  rw [← he₁]
  linarith

end Sharp.IID.Ranked
