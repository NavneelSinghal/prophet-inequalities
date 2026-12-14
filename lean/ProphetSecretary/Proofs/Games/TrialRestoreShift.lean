module

public import ProphetSecretary.Proofs.Games.Flow
public import ProphetSecretary.Trials
public import ProphetSecretary.Proofs.Games.Shift
public import ProphetSecretary.Proofs.Games.FirstReachLaw

/-! Payment on expiry as a downward shift of labels and stream amounts.
After the shift, discard all zero stream points. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud

namespace Sharp.PS.Restore
open Game Late
variable {G : Game} {B z x : ℝ}

private def down (G : Game) (z : ℝ) : Game :=
  { shift G z with ν := (G.ν.map (lowerBy z)).restrict (Ioi 0) }

private theorem preimage_le (z : ℝ) (hx : 0 ≤ x) :
    lowerBy z ⁻¹' Iic x = Iic (x+z) := by
  ext y
  simp only [mem_preimage,mem_Iic,lowerBy,max_le_iff,and_iff_left hx,sub_le_iff_le_add]

private theorem preimage_gt (z : ℝ) (hx : 0 ≤ x) :
    lowerBy z ⁻¹' Ioi x = Ioi (x+z) := by
  rw [← compl_Iic,preimage_compl,preimage_le z hx,compl_Iic]

private theorem stream_tail (G : Game) (z : ℝ) (hx : 0 ≤ x) :
    (down G z).ν (Ioi x) = G.ν (Ioi (x+z)) := by
  rw [down,Measure.restrict_apply measurableSet_Ioi,inter_eq_left.mpr (Ioi_subset_Ioi hx),
    Measure.map_apply (lower_meas z) measurableSet_Ioi,preimage_gt z hx]

private theorem down_tail (G : Game) (hz : 0 ≤ z) (hx : 0 ≤ x) :
    (down G z).intensity (Ioi x) = G.intensity (Ioi (x+z)) := by
  rw [intensity,intensity,add_apply,add_apply,stream_tail G z hx,
    Measure.sum_apply _ measurableSet_Ioi,Measure.sum_apply _ measurableSet_Ioi]
  refine congrArg (_ + ·) (tsum_congr fun i => ?_)
  by_cases hi : i ∈ G.active
  · simp only [down,shift,hi,ite_true,Measure.restrict_apply measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hx),inter_eq_left.mpr (Ioi_subset_Ioi (add_nonneg hx hz)),
      Measure.map_apply (lower_meas z) measurableSet_Ioi,preimage_gt z hx]
  · simp [down,shift,hi]

private theorem down_zero (G : Game) (z : ℝ) : (down G z).ν {0} = 0 := by
  rw [down,Measure.restrict_apply (measurableSet_singleton _),
    singleton_inter_of_notMem (show (0:ℝ) ∉ Ioi 0 from lt_irrefl _),measure_empty]

private theorem down_bounded (h : G.bounded B) (hf : G.active.Finite) (hz : 0 ≤ z) :
    (down G z).bounded B := by
  have hn : ∀ᵐ y ∂G.ν.map (lowerBy z), y ∈ Icc 0 B := by
    refine (ae_map_iff (lower_meas z).aemeasurable measurableSet_Icc).mpr ?_
    exact h.2.2.2.1.mono fun _ hy =>
      ⟨le_max_right _ _,max_le ((sub_le_self _ hz).trans hy.2) h.1⟩
  refine ⟨h.1,h.2.1,(shift_bounded h hf hz).2.2.1,ae_restrict_of_ae hn,
    (down_zero G z).trans_lt ENNReal.zero_lt_top,fun x hx => ?_⟩
  rw [down_tail G hz hx.le]
  exact h.2.2.2.2.2 _ (add_pos_of_pos_of_nonneg hx hz)

private theorem labels_eq (h : G.bounded B) (z : ℝ) (hx : 0 ≤ x) :
    Slots.labelCDF (down G z) x = Slots.labelCDF G (x+z) := by
  refine tprod_congr fun i => ?_
  by_cases hi : i ∈ G.active
  · have := (h.2.2.1 i hi).1.1
    have := (Measure.isProbabilityMeasure_map_iff (μ := G.law i)
      (lower_meas z).aemeasurable).mpr (h.2.2.1 i hi).1.1
    simp only [clocks,Slots.below,down,shift,hi,ite_true,Measure.prod_prod,
      Measure.map_apply (lower_meas z) measurableSet_Iic,preimage_le z hx]
  · simp only [clocks,Slots.below,down,shift,hi,ite_false]

private theorem max_law (h : G.bounded B) (hr : (down G z).bounded B) (hz : 0 ≤ z)
    [IsFiniteMeasure G.ν] :
    (down G z).sample.map (down G z).M = G.sample.map (lowerBy z ∘ G.M) := by
  have := sample_prob hr
  have : IsFiniteMeasure (down G z).ν := by unfold down; infer_instance
  have hm := (lower_meas z).comp G.measurable_M
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply hm measurableSet_Iic]
  rcases le_or_gt 0 t with ht|ht
  · have hp := add_nonneg ht hz
    rw [preimage_comp,preimage_le z ht,← Measure.map_apply G.measurable_M measurableSet_Iic,
      Slots.maximum_Iic hr ht,Slots.maximum_Iic h hp,labels_eq h z ht,
      Slots.streamCDF,Slots.streamCDF,(Slots.band_hasProd _ ht).tprod_eq,
      (Slots.band_hasProd _ hp).tprod_eq,Slots.maxLaw_Iic _ ht,Slots.maxLaw_Iic _ hp,
      measureReal_def,stream_tail G z ht]
    rfl
  · have he : (lowerBy z ∘ G.M) ⁻¹' Iic t = ∅ := by
      ext w
      exact iff_of_false (fun hw => ht.not_ge ((le_max_right _ _).trans hw)) id
    rw [Slots.maximum_Iic_neg _ ht,he,measure_empty]

private theorem down_prophet (h : G.bounded B) (hr : (down G z).bounded B) (hz : 0 ≤ z)
    [IsFiniteMeasure G.ν] : G.P-z ≤ (down G z).P := by
  have := sample_prob h
  have he : (∫ w, (down G z).M w ∂(down G z).sample) =
      ∫ w, lowerBy z (G.M w) ∂G.sample := by
    have hu := congrArg (fun μ : Law => ∫ x, x ∂μ) (max_law h hr hz)
    simpa only [integral_map (down G z).measurable_M.aemeasurable
      (show AEStronglyMeasurable (fun x : ℝ => x) _ from measurable_id.aestronglyMeasurable),
      integral_map ((lower_meas z).comp G.measurable_M).aemeasurable
      (show AEStronglyMeasurable (fun x : ℝ => x) _ from measurable_id.aestronglyMeasurable),
      Function.comp_apply] using hu
  have hi := (integrable_M h).sub (integrable_const z)
  have hl : (∫ w, G.M w - z ∂G.sample) ≤ ∫ w, lowerBy z (G.M w) ∂G.sample :=
    integral_mono hi (hi.sup (integrable_const (0:ℝ))) (fun _ => le_max_left _ _)
  rw [integral_sub (integrable_M h) (integrable_const z),integral_const,probReal_univ,one_smul] at hl
  rw [P,P,he,add_sub_assoc]
  exact add_le_add le_rfl hl

private theorem gain_map (μ : Law) (z : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    Flow.gain (μ.map (lowerBy z)) v = Flow.gain μ (v+z) := by
  have hm : Measurable (fun x : ℝ => pos (x-v)) :=
    (measurable_id.sub measurable_const).max measurable_const
  rw [Flow.gain,Flow.gain,integral_map (lower_meas z).aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change pos (lowerBy z x - v) = pos (x - (v+z))
  by_cases hx : z ≤ x
  · rw [lowerBy,max_eq_left (sub_nonneg.mpr hx),sub_sub,add_comm z v]
  · have hle := le_of_not_ge hx
    rw [lowerBy,max_eq_right (sub_nonpos.mpr hle),pos,pos,
      max_eq_right (sub_nonpos.mpr hv),
      max_eq_right (sub_nonpos.mpr (hle.trans (le_add_of_nonneg_left hv)))]

theorem shifted (h : G.finiteUnit) (hf : G.active.Finite) (hz : 0 ≤ z) :
    ∃ R : Game, R.finiteUnit ∧ R.active = G.active ∧ G.P-z ≤ R.P ∧
      ∀ j ∈ G.indices, ∀ v ≥ 0, Flow.gain (R.marks j) v = Flow.gain (G.marks j) (v+z) := by
  obtain ⟨B,hb⟩ := h.1.1
  have : IsFiniteMeasure G.ν := ⟨(First.stream_pos h).1⟩
  have hr := down_bounded hb hf hz
  have hc : (down G z).finiteCount := by
    rw [finiteCount,down_tail G hz le_rfl,zero_add]
    exact (measure_mono (Ioi_subset_Ioi hz)).trans_lt h.2.2
  refine ⟨down G z,⟨⟨⟨B,hr⟩,h.1.2.1,down_zero G z⟩,h.2.1,hc⟩,rfl,
    down_prophet hb hr hz,?_⟩
  intro j _ v hv
  cases j with
  | succ i => exact gain_map _ z hv
  | zero =>
    rw [marks,marks,← gain_map G.ν z hv,Flow.gain,Flow.gain,down,
      ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change (Ioi (0:ℝ)).indicator (fun t => pos (t-v)) x = pos (x-v)
    by_cases hx : x ∈ Ioi (0:ℝ)
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx,pos,max_eq_right (sub_nonpos.mpr ((le_of_not_gt hx).trans hv))]

end Sharp.PS.Restore
