module

public import ProphetSecretary.Proofs.Games.NormalData
import ProphetSecretary.Proofs.Games.NormalFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The maximum among the ordinary sources is zero with probability
strictly between zero and one. For the upper bound, a rule waiting for
the distinguished label after time 0.27 suffices. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Normalize
open Game

variable {G : Game} {d : ℝ}

theorem ordinary_sample (h : Ready G d) :
    (ordinary G).sample.map (ordinary G).M = G.sample.map (G.rivals 1) := by
  let S := (ordinary G).active
  have mp : MeasurePreserving (Pending.project S) G.sample (ordinary G).sample :=
    Pending.project_map h.bound (fun _ hi => hi.1)
  rw [← mp.map_eq,Measure.map_map (ordinary G).measurable_M mp.measurable]
  congr 1
  funext w
  rw [Function.comp_apply,Prophet.rivals_eq G 0]
  have he : (ordinary G).events (Pending.project S w) = (ordinary G).events w := by
    unfold events
    have hl : (fun i => (((Pending.project S w).1 i).1,i+1,((Pending.project S w).1 i).2)) '' S =
        (fun i => ((w.1 i).1,i+1,(w.1 i).2)) '' S :=
      image_congr fun i hi => by simp [Pending.project,Pending.mark,hi]
    rw [hl]
    rfl
  exact congrArg maximum he

private def late : Policy := fun _ _ e => source e = 1 ∧ 0.27 < e.1

private theorem late_candidates (h : Ready G d) (z : ℝ × Sample) :
    G.candidates late z = if 0.27 < (z.2.1 0).1 then {((z.2.1 0).1,1,(z.2.1 0).2)} else ∅ := by
  ext e
  constructor
  · rintro ⟨he,hj,ht⟩
    have hx := Cal.Label.label_eq (i:=0) he hj
    subst e
    rw [ite_eq_left ht]
    exact rfl
  · split
    next ht =>
      rintro rfl
      exact ⟨Or.inl ⟨0,h.active,rfl⟩,rfl,ht⟩
    simp

private theorem late_legal (h : Ready G d) : G.Legal late := by
  apply legal_of_decisions
  · intro e he
    exact (measurable_snd (G.measurable_event he)).inter
      ((measurableSet_eq_fun (he.snd.fst.comp measurable_snd) measurable_const).inter
        (measurableSet_lt measurable_const (he.fst.comp measurable_snd)))
  · refine .of_forall fun z hn => ?_
    rw [late_candidates h] at hn ⊢
    split at hn
    next ht =>
      rw [ite_eq_left ht]
      exact ⟨_,rfl,fun _ hb => (congrArg Prod.fst (mem_singleton_iff.mp hb)).symm.le⟩
    exact hn.elim (fun _ ha => ha.elim)

private def payoff (p : ℝ × ℝ) :=
  1 + (Ioi 0.27 ×ˢ univ).indicator (fun q : ℝ × ℝ => (q.2-1)+q.1) p

private theorem payoff_mean (μ : Law) (ho : Offer μ) :
    (∫ p, payoff p ∂uniform.prod μ) = 0.73 * (∫ y, y ∂μ) + 0.73355 := by
  have := ho.1
  have ht : Integrable id uniform := continuous_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hi : Integrable payoff (uniform.prod μ) :=
    (integrable_const 1).add ((((ho.2.2.comp_snd uniform).sub (integrable_const 1)).add
      (ht.comp_fst μ)).indicator (measurableSet_Ioi.prod MeasurableSet.univ))
  have he (y : ℝ) : (∫ t, payoff (t,y) ∂uniform) = 0.73*y + 0.73355 := by
    have hf : Integrable (fun t => y-1+t) uniform := (integrable_const _).add ht
    have hp (t : ℝ) : payoff (t,y) = 1 + (Ioi 0.27).indicator (fun u => y-1+u) t := by
      simp [payoff,indicator]
    simp_rw [hp]
    rw [integral_add (integrable_const _) (hf.indicator measurableSet_Ioi),integral_const,
      probReal_univ,one_smul,integral_indicator measurableSet_Ioi,uniform,
      Measure.restrict_restrict measurableSet_Ioi,inter_comm,Ioc_inter_Ioi,
      max_eq_right (by norm_num : (0:ℝ) ≤ 0.27),
      ← intervalIntegral.integral_of_le (by norm_num : (0.27:ℝ) ≤ 1),
      intervalIntegral.integral_add (g:=fun t : ℝ => t) intervalIntegrable_const
        (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_const,smul_eq_mul,integral_id]
    ring
  rw [integral_prod_symm _ hi]
  simp_rw [he]
  rw [integral_add (show Integrable (fun y => 0.73*y) μ from ho.2.2.const_mul _)
      (integrable_const _),integral_const_mul,integral_const,probReal_univ,one_smul]

private theorem late_bound (h : Ready G d) :
    0.73*(∫ y, y ∂G.law 0) + 0.73355 ≤ G.V := by
  have := sample_prob h.bound
  have ho := (h.bound.2.2.1 _ h.active).1
  have := ho.1
  have mp := (label_marginal h.bound 0 h.active).comp (measurePreserving_snd (μ := uniform))
  have hm : Measurable payoff :=
    measurable_const.add (((measurable_snd.sub measurable_const).add measurable_fst).indicator
      (measurableSet_Ioi.prod MeasurableSet.univ))
  rw [← payoff_mean _ ho,← integral_pull mp hm]
  refine le_trans (le_of_eq ?_) (value_le_V h.bound (late_legal h))
  apply integral_congr_ae
  filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae (times_ae h.bound)] with z hz
  have ht : (z.2.1 0).1 ≤ 1 := (hz _ (Or.inl ⟨0,h.active,rfl⟩)).2
  change payoff (z.2.1 0) = G.score (first (G.candidates late z))
  rw [late_candidates h]
  split
  next hlate =>
    rw [Slots.first_eq_of_inj (injOn_singleton _ _) ⟨rfl,fun _ hb =>
      (congrArg Prod.fst (mem_singleton_iff.mp hb)).symm.le⟩]
    simp [payoff,indicator,hlate,score,h.unit,h.ext.1.2.1,amount,elapsed,min_eq_right ht]
    ring
  next hlate =>
    have he : first ∅ = expiry := by simp [first,firstIn]
    rw [he,G.score_expiry]
    simp [payoff,indicator,hlate,h.unit,h.ext.1.2.1]

private theorem ordinary_not_zero (h : Ready G d) (hc : c < 0.723) :
    ¬∀ᵐ w ∂(ordinary G).sample, (ordinary G).M w = 0 := by
  intro hz
  have hr : ∀ᵐ w ∂G.sample, G.rivals 1 w = 0 := by
    have he := congrArg (fun μ : Law => μ {0}ᶜ) (ordinary_sample h)
    rw [Measure.map_apply (ordinary G).measurable_M (measurableSet_singleton _).compl,
      Measure.map_apply (Prophet.rivals_meas G 0) (measurableSet_singleton _).compl] at he
    exact ae_iff.mpr (he.symm.trans (ae_iff.mp hz))
  have ho := (h.bound.2.2.1 _ h.active).1
  have := sample_prob h.bound
  have mp := mark_marginal h.bound 0 h.active
  have hM : (∫ w, G.M w ∂G.sample) ≤ ∫ y, y ∂G.law 0 := by
    change _ ≤ ∫ y, id y ∂G.law 0
    rw [← integral_pull mp measurable_id]
    refine integral_mono_ae (integrable_M h.bound) (mp.integrable_comp_of_integrable ho.2.2) ?_
    filter_upwards [hr,amounts_bounded h.bound,mp.quasiMeasurePreserving.ae ho.2.1] with w hw hu hx
    apply M_le_of_forall hx
    intro e he
    by_cases hj : source e = 1
    · rw [Cal.Label.label_eq (i:=0) he hj]
      exact le_rfl
    · refine le_trans (b:=G.rivals 1 w) ?_ (hw.le.trans hx)
      refine le_csSup ⟨G.V,?_⟩ (Or.inr ⟨e,⟨he,Or.inr hj⟩,rfl⟩)
      rintro _ (rfl|⟨a,ha,rfl⟩)
      · exact h.bound.1
      · exact hu a ha.1
  have hP : 0 < G.P := by
    rw [P,h.unit]
    exact add_pos_of_pos_of_nonneg one_pos (integral_nonneg G.M_nonneg)
  have he := h.ext.2.2.trans_lt (mul_lt_mul_of_pos_right hc hP)
  rw [P,h.unit] at he
  have hn : 0 ≤ ∫ y, y ∂G.law 0 := integral_nonneg_of_ae ho.2.1
  linarith only [he,hM,late_bound h,hn]

theorem ordinary_law (h : Ready G d) (hc : c < 0.723) :
    prob (ordinary G).sample (fun w => (ordinary G).M w = 0) ∈ Ioo (0:ℝ) 1 ∧
      (levels G).Nonempty := by
  have hb : (ordinary G).bounded G.V := bounded_without h.bound 1
  have := sample_prob hb
  have hz := ordinary_not_zero h hc
  refine ⟨⟨?_,?_⟩,?_⟩
  · have ht : (ordinary G).intensity (Ioi 0) < ⊤ :=
      ((G.intensity_active_subset (S:=(ordinary G).active) (fun _ hi => hi.1)) _).trans_lt h.finite
    have hp := void_pos hb le_rfl ht h.fail
    have he (w : Sample) : (ordinary G).M w = 0 ↔ (ordinary G).M w ≤ 0 :=
      ⟨fun h => h.le,fun h => le_antisymm h ((ordinary G).M_nonneg w)⟩
    simp_rw [prob,he]
    exact ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  · unfold prob
    refine lt_of_le_of_ne measureReal_le_one fun he => hz ?_
    rw [ae_iff]
    apply (prob_compl_eq_zero_iff (measurableSet_eq_fun (ordinary G).measurable_M
      (measurable_const (a:=(0:ℝ))))).mpr
    rw [← ofReal_measureReal (measure_ne_top _ _),he,ENNReal.ofReal_one]
  · by_contra hn
    have ht (j : ℕ) (hj : j ∈ (ordinary G).indices) : ∀ᵐ x ∂G.marks j, x ≤ 0 :=
      (Cal.support_ae _).mono fun x hx => le_of_not_gt fun hpos => hn ⟨x,hpos,j,hj,hx⟩
    have ha := amounts_ae hb (p:=fun x => x ≤ 0) le_rfl
      (fun i hi => ht (i+1) (Or.inr ⟨i,hi,rfl⟩)) (ht 0 (Or.inl rfl))
    exact hz (ha.mono fun w hw => le_antisymm (M_le_of_forall le_rfl hw)
      ((ordinary G).M_nonneg w))

end Sharp.PS.Normalize
