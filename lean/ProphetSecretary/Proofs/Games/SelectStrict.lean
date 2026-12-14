module

public import ProphetSecretary.Proofs.Games.SelectStrictPath

/-! The positive support of each label stays strictly below the
initial continuation value with that label excluded. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Select
open Game

variable {G : Game} {i : ℕ}

private theorem selected_pos (h : G.Extremal) (hi : i ∈ G.active)
    (hi' : 0 < G.law i (Ioi 0)) (hp : ∀ x > 0, 0 < G.R (i+1) x) :
    0 < G.sample (Cal.Label.chosen G i univ) := by
  obtain ⟨B,hb⟩ := h.1.1
  have := sample_prob hb
  have := (hb.2.2.1 i hi).1.1
  have hm := Cal.Label.chosen_meas (Cut.legal_opt hb h.1.2.1 h.2.1) i MeasurableSet.univ
  have hf : Measurable (fun z => if Cal.Label.put i z ∈ Cal.Label.chosen G i univ then
      (1:ℝ≥0∞) else 0) :=
    Measurable.ite ((Cal.Label.put_map hb hi).measurable hm) measurable_const measurable_const
  have hmass : Measurable (Cal.Label.mass G i (Cal.Label.chosen G i univ)) :=
    hf.lintegral_prod_right'.lintegral_prod_right'
  rw [Cal.Label.total hb hi hm]
  apply pos_iff_ne_zero.mpr
  intro hz
  have he := (lintegral_eq_zero_iff hmass).mp hz
  apply hi'.ne'
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [he,Cal.Label.chosen_mass hb h.1.2.1 hi univ] with x hx hx' hh
  rw [hx',ite_eq_left (mem_univ x)] at hx
  exact (ENNReal.ofReal_pos.mpr (hp x hh)).ne' hx

private theorem longer (h : G.Extremal) (hi : i ∈ G.active)
    (hs : 0 < G.sample (Cal.Label.chosen G i univ)) :
    G.duration < ∫ w, lifetime G (i+1) w ∂G.sample := by
  obtain ⟨B,hb⟩ := h.1.1
  have := sample_prob hb
  have hm : Measurable (fun z : Sample × ℝ => ind (G.H (i+1) z.2 z.1)) :=
    Measurable.ite (measurableSet_setOfPred.mpr (measurable_H hb h.1.2.1 _))
      measurable_const measurable_const
  have hi' : Integrable (fun z : Sample × ℝ => ind (G.H (i+1) z.2 z.1))
      (G.sample.prod uniform) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun _ => ?_)
    unfold ind
    split <;> simp
  have hj : Integrable (lifetime G (i+1)) G.sample := hi'.integral_prod_left
  have hl := lifetime_path h i hi
  have hp : Measurable G.picked :=
    (Cut.legal_opt hb h.1.2.1 h.2.1).1.comp (measurable_const.prodMk measurable_id)
  have he : Integrable (fun w => elapsed (G.picked w)) G.sample := by
    refine Integrable.of_bound (measurable_const.min hp.fst).aestronglyMeasurable 1 ?_
    filter_upwards [hl] with w hw
    rw [Real.norm_of_nonneg hw.1.1]
    exact hw.1.2
  have hn : ∀ᵐ w ∂G.sample, 0 ≤ lifetime G (i+1) w - elapsed (G.picked w) :=
    hl.mono fun _ hw => sub_nonneg.mpr hw.2.1
  rw [duration,← sub_pos,← integral_sub hj he]
  refine (integral_nonneg_of_ae hn).lt_of_ne fun hz => ?_
  have hz' := (integral_eq_zero_iff_of_nonneg_ae hn (hj.sub he)).mp hz.symm
  apply hs.ne'
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hl,hz'] with w hw hw' hw''
  exact (sub_pos.mpr (hw.2.2 hw'')).ne' hw'

private theorem R_full (h : G.Extremal) (i : ℕ) {x : ℝ} (hx : G.v (G.active \ {i}) 1 ≤ x) :
    G.R (i+1) x = ∫ w, lifetime G (i+1) w ∂G.sample := by
  obtain ⟨B,hb⟩ := h.1.1
  apply integral_congr_ae
  filter_upwards with w
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hu : ∀ᵐ t ∂uniform, t ∈ Ioo (0:ℝ) 1 := by
    rw [uniform,← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  apply integral_congr_ae
  filter_upwards [hu] with t ht
  have hs : 1-t ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr ht.2,sub_le_self 1 ht.1.le⟩
  have hsub : (G.without (i+1)).pending w t ⊆ G.active \ {i} := by
    rintro k ⟨⟨hk,hne⟩,_⟩
    exact ⟨hk,fun he => hne (congrArg Nat.succ he)⟩
  have hw : G.W (i+1) t w < x :=
    (v_mono hb (Ioc_subset_Icc_self hs) hsub).trans_lt
      ((Time.strict hb h.2.1 h.1.2.1 _ sdiff_subset hs ⟨zero_lt_one,le_rfl⟩
        (sub_lt_self _ ht.1)).trans_le hx)
  simp only [hw,and_true]

theorem strict (h : G.Extremal) (hcal : G.calibrated) (hc : 0 < c)
    (hp : ∀ j ∈ G.indices, ∀ x > 0, 0 < G.R j x) : G.strictSupport := by
  intro i hi hi'
  obtain ⟨B,hb⟩ := h.1.1
  have := sample_prob hb
  have := (hb.2.2.1 i hi).1.1
  have hj : i+1 ∈ G.indices := Or.inr ⟨i,hi,rfl⟩
  have ha : ∀ᵐ x ∂G.law i, x ∈ Icc (0:ℝ) B ∩ (G.law i).support := by
    filter_upwards [(hb.2.2.1 i hi).1.2.1,(hb.2.2.1 i hi).2,Cal.support_ae (G.law i)] with x hx hy hz
    exact ⟨⟨hx,hy⟩,Cal.support_iff.mp hz⟩
  have hcomp : IsCompact (Icc (0:ℝ) B ∩ (G.law i).support) :=
    isCompact_Icc.inter_right Measure.isClosed_support
  obtain ⟨b,hb',hmax⟩ := hcomp.exists_isMaxOn ha.exists continuousOn_id
  have hu : ∀ᵐ x ∂G.law i, x ≤ b := ha.mono fun _ hx => hmax hx
  refine ⟨b,?_,hu⟩
  have hpos : 0 < b := by
    by_contra! hle
    exact hi'.ne' (measure_eq_zero_iff_ae_notMem.mpr
      (hu.mono fun _ hx hy => (hx.trans hle).not_gt hy))
  by_contra! hle
  have hl := longer h hi (selected_pos h hi hi' (hp _ hj))
  rw [← R_full h i hle,hcal.2.2.2.2.2.2,
    (hcal.2.2.1 _ hj b hpos (Cal.support_iff.mpr hb'.2)).1] at hl
  exact hl.not_ge (mul_le_of_le_one_right hc.le (by simp [prob]))

end Sharp.PS.Select
