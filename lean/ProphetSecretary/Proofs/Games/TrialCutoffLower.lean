module

public import ProphetSecretary.Proofs.Games.TrialCutoffData

/-! A principal trial at d wins at least when all ordinary offers vanish.
Dropping the requirement of reaching its clock gives the lower estimate. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Cutoff
open Game

variable {E : Normal}

theorem cutoff_eq (E : Normal) :
    E.cutoffTime = ∫ w, ∫ t, ind (E.G.W 1 t w < E.d) ∂uniform ∂E.G.sample := by
  apply integral_congr_ae
  filter_upwards with w
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun t => ind (E.G.W 1 t w < E.d)) 1
  rw [intervalIntegral.integral_of_le zero_le_one]
  rwa [sub_self,sub_zero,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one] at he

private theorem w_int (h : E.valid) (w : Sample) :
    Integrable (fun t => ind (E.G.W 1 t w < E.d)) uniform := by
  have hw := (measurable_W h.2.2.2.1 h.1.1.2.1 1).comp (measurable_prodMk_left (x := w))
  have hm : Measurable (fun t => ind (E.G.W 1 (max 0 (min 1 t)) w < E.d)) :=
    Measurable.ite (measurableSet_lt hw measurable_const) measurable_const measurable_const
  have hi := Integrable.of_bound (μ := uniform) hm.aestronglyMeasurable 1
    (.of_forall fun t => by unfold ind; split <;> simp)
  have ht : ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  exact hi.congr (ht.mono fun t ht => by simp only [W_clamp _ _ _ (Ioc_subset_Icc_self ht)])

private theorem outer_int (h : E.valid) :
    Integrable (fun w => ∫ t, ind (E.G.W 1 t w < E.d) ∂uniform) E.G.sample := by
  have := sample_prob h.2.2.2.1
  have hm : Measurable (fun z : Sample × ℝ =>
      ind (E.G.W 1 (max 0 (min 1 z.2)) z.1 < E.d)) :=
    Measurable.ite (measurableSet_lt (measurable_W h.2.2.2.1 h.1.1.2.1 1) measurable_const)
      measurable_const measurable_const
  have hi := Integrable.of_bound (μ := E.G.sample.prod uniform) hm.aestronglyMeasurable 1
    (.of_forall fun z => by unfold ind; split <;> simp)
  have ht : ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  refine hi.integral_prod_left.congr (.of_forall fun w => integral_congr_ae ?_)
  filter_upwards [ht] with t ht
  simp only [W_clamp _ _ _ (Ioc_subset_Icc_self ht)]

theorem lower (h : E.valid) : c*E.q ≤ E.cutoffTime := by
  have hb := h.2.2.2.1
  have hp : 0 < E.G.P :=
    add_pos_of_pos_of_nonneg h.1.2.1 (integral_nonneg (M_nonneg E.G))
  have hv := wait_le_V hb
  rw [h.1.1.2.1,add_zero,h.1.2.2] at hv
  have hc := pos_of_mul_pos_left (h.1.2.1.trans_le hv) hp.le
  have hi : 0 ∈ E.G.active := h.2.2.2.2.2.2.2.1
  have ha : 0 < E.G.law 0 {E.d} :=
    ENNReal.toReal_pos_iff.mp h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 |>.1
  have hs : supports (E.G.law 0) E.d := fun ε hε =>
    ha.trans_le (measure_mono (singleton_subset_iff.mpr ⟨sub_lt_self _ hε,lt_add_of_pos_right _ hε⟩))
  have hr := (h.2.2.2.2.2.1.2.2.1 1 (Or.inr ⟨0,hi,rfl⟩) E.d (d_pos h) hs).1
  have hq : E.q ≤ prob E.G.sample (fun w => E.G.rivals 1 w < E.d) := by
    have := sample_prob hb
    have mp : MeasurePreserving (Pending.project E.ordinary.active) E.G.sample E.ordinary.sample :=
      Pending.project_map hb (fun _ hi => hi.1)
    have hm : MeasurableSet {w | E.ordinary.M w = 0} :=
      measurableSet_eq_fun E.ordinary.measurable_M measurable_const
    have he (w : Sample) : E.ordinary.events (Pending.project E.ordinary.active w) =
        E.ordinary.events w := by
      unfold events
      congr 1
      exact image_congr fun i hi => by simp [Pending.project,Pending.mark,hi]
    refine le_trans (mp.measureReal_preimage hm.nullMeasurableSet).symm.le
      (measureReal_mono ?_)
    intro w hw
    change E.ordinary.M (Pending.project E.ordinary.active w) = 0 at hw
    rw [M,he] at hw
    change E.G.rivals 1 w < E.d
    rw [Prophet.rivals_eq E.G 0]
    exact hw.trans_lt (d_pos h)
  refine (mul_le_mul_of_nonneg_left hq hc.le).trans (hr.ge.trans ?_)
  rw [R,cutoff_eq]
  refine integral_mono_of_nonneg (.of_forall fun w =>
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => by unfold ind; split <;> simp))
    (outer_int h) (.of_forall fun w => ?_)
  dsimp only
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine integral_mono_of_nonneg (.of_forall fun _ => by simp [ind]; split <;> simp)
    (w_int h w) (.of_forall fun t => ?_)
  dsimp only [ind]
  split_ifs with ht hh
  · exact le_rfl
  · exact (hh ht.2).elim
  · exact zero_le_one
  · exact le_rfl

end Sharp.PS.Cutoff
