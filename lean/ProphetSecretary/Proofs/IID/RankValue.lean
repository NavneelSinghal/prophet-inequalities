module

import all ProphetSecretary.Proofs.IID.BellmanIntegral
public import ProphetSecretary.Proofs.IID.RankValueStream
public import ProphetSecretary.Proofs.IID.Online
import Mathlib.Tactic.Linarith

/-! Bellman verification for policies observing ranks. The deterministic
offer has the original amount. For a stream event its rank is used in
the stopping rule and its amount is used in the balance inequality. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.IID.Ranked
open Game
variable {I : Ranked} {r : Policy} {u t : ℝ} {b : Batch} {v w : ℝ → ℝ}

namespace RankValue

private theorem payment (hr : I.legal r) :
    Integrable (fun z => reward I (I.chosen r z)) (I.draws none) := by
  have hA := measurable_selected hr (box_meas I.rate)
  have hc := measurable_constant hr
  have hi := ((integrable_const I.d).indicator hc).add
    ((integrable_indicator_iff hA).mpr (selected_reward_int hr))
  refine hi.congr ?_
  filter_upwards [I.partition r] with z hz
  change I.chosen r z ≠ expiry ↔ source (I.chosen r z) = 1 ∨
    z ∈ I.selected r (box I.rate) at hz
  rw [Pi.add_apply,reward]
  by_cases h : I.chosen r z = expiry
  · have hh := not_or.mp (mt hz.mpr (not_not.mpr h))
    rw [indicator_of_notMem (show z ∉ I.constant_event r from hh.1),
      indicator_of_notMem hh.2,ite_eq_left h,add_zero]
  · rw [ite_eq_right h]
    rcases hz.mp h with hc'|hs
    · have hnot : z ∉ I.selected r (box I.rate) :=
        fun hx => one_ne_zero (hc'.symm.trans hx.2.1)
      rw [indicator_of_mem (show z ∈ I.constant_event r from hc'),indicator_of_notMem hnot,
        ite_eq_left hc',add_zero]
    · have hnot : source (I.chosen r z) ≠ 1 := fun hh => one_ne_zero (hh.symm.trans hs.2.1)
      rw [indicator_of_notMem (show z ∉ I.constant_event r from hnot),indicator_of_mem hs,
        ite_eq_right hnot,zero_add]

private theorem balance (h : I.equations v w) (ht : t ∈ Ioo (0:ℝ) 1) (hb : Sound b t)
    {e : Event} (he : e = pick I r t u b) :
    let C := I.quote v w 1 true t
    reward I e + I.cost 1 C (elapsed e) ≤
      I.budget v w 1 (I.pre r u b) t + bonus I C e := by
  have hs : (1:ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one,le_rfl⟩
  have hel : elapsed e ∈ Icc (0:ℝ) 1 := he.symm ▸ duration hb ht
  have hp : I.pre r u b < t ↔ elapsed e < t := by
    unfold pick at he
    rw [before_iff hb ht le_rfl,← he,elapsed,min_lt_iff,or_iff_right ht.2.not_gt]
  have hc := cost_split h hs ht true hel
  have hc' : e ≠ (t,1,I.d) → reward I e - bonus I (I.quote v w 1 true t) e ≤
      I.priceAt v w 1 true t (elapsed e) := by
    intro hn
    rcases (scene_stop_cases hb ht he).1 with rfl|ha|⟨he₀,he₁,_⟩
    · have ht' : ¬ (1:ℝ) < t := ht.2.not_gt
      simp [reward,bonus,priceAt,show elapsed expiry = 1 by norm_num [elapsed,expiry],ht',vt,h.1]
    · exact (hn ha.2).elim
    · have hn' : e ≠ expiry := by
        intro hx
        rw [hx] at he₁
        norm_num [expiry] at he₁
      rw [reward,ite_eq_right hn',ite_eq_right (show source e ≠ 1 by rw [he₀]; norm_num),
        bonus,ite_eq_left ⟨he₀,hn'⟩,quote_eq (Ioo_subset_Icc_self he₁),
        show elapsed e = e.1 from min_eq_right he₁.2.le]
      exact sub_le_comm.mp (le_max_left _ _)
  dsimp only
  simp only [hc,budget,hp,ite_true]
  by_cases ha : e = (t,1,I.d)
  · rw [ha]
    simp [reward,bonus,source,elapsed,expiry,min_eq_right ht.2.le]
  have hh := hc' ha
  simp only [priceAt,true_and] at hh
  by_cases hl : elapsed e < t
  · have hx : I.pre r u b = elapsed e := by
      have hh' := (before_iff hb ht le_rfl I r u).mp (hp.mpr hl)
      rw [pre_eq hb ht hh',he,pick,elapsed,min_eq_right (hh'.trans ht.2).le]
    rw [ite_eq_left hl,hx,min_eq_right hl.le]
    rw [ite_eq_left hl] at hh
    linarith only [hh]
  · rw [ite_eq_right hl,min_eq_left (le_of_not_gt hl)]
    rw [ite_eq_right hl] at hh
    linarith only [hh,le_max_right I.d (vt v 1 t)]

private theorem cost_integrable (h : I.equations v w) (hr : I.legal r)
    (ht : t ∈ Ioo (0:ℝ) 1) (u : ℝ) :
    Integrable (fun b => I.cost 1 (I.quote v w 1 true t) (elapsed (pick I r t u b)))
      (batchLaw I.ranks) := by
  have hs : (1:ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one,le_rfl⟩
  let a := fun b => elapsed (pick I r t u b)
  have hma : Measurable a := measurable_const.min (pick_meas hr t u).fst
  have ha : ∀ᵐ b ∂batchLaw I.ranks, a b ∈ Icc (0:ℝ) 1 :=
    (sound I t).mono fun _ hb => duration hb ht
  have hm : Measurable (fun b => min t (a b)) := measurable_const.min hma
  have hl : ∀ᵐ b ∂batchLaw I.ranks, min t (a b) ∈ Icc (0:ℝ) 1 :=
    ha.mono fun _ hx => ⟨le_min ht.1.le hx.1,(min_le_left _ _).trans ht.2.le⟩
  exact ((unit_int (K_cont h hs) hm hl).add
    ((unit_int (vt_cont h hs) hm hl).sub (unit_int (vt_cont h hs) hma ha))).congr
      (ha.mono fun _ hx => (cost_split h hs ht true hx).symm)

private theorem budget_integral (h : I.equations v w) (hr : I.legal r) (u : ℝ) :
    Integrable (fun z : ℝ × Batch => I.budget v w 1 (I.pre r u z.2) z.1)
      (uniform.prod (batchLaw I.ranks)) ∧
    (∫ t, ∫ b, I.budget v w 1 (I.pre r u b) t ∂batchLaw I.ranks ∂uniform) = w 1 := by
  have hs : (1:ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one,le_rfl⟩
  have hm : Measurable (I.pre r u) := measurable_const.min (pick_meas hr 1 u).fst
  have hu : ∀ᵐ b ∂batchLaw I.ranks, I.pre r u b ∈ Icc (0:ℝ) 1 :=
    (sound I 1).mono fun _ hb => pre_mem I r u hb
  have ht : ∀ᵐ t ∂uniform, t ∈ Icc (0:ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun _ hx => Ioc_subset_Icc_self hx)
  have h1 := (unit_int ((ut_cont h hs).add (K_cont h hs)) hm hu).comp_snd uniform
  have h2 := (unit_int ((continuousOn_const.sup (vt_cont h hs)).add (K_cont h hs))
    measurable_id ht (f:=fun t => max I.d (vt v 1 t) + I.K w 1 t)).comp_fst (batchLaw I.ranks)
  have hg : MeasurableSet {z : ℝ × Batch | I.pre r u z.2 < z.1} :=
    measurableSet_lt (hm.comp measurable_snd) measurable_fst
  have hi : Integrable (fun z : ℝ × Batch => I.budget v w 1 (I.pre r u z.2) z.1)
      (uniform.prod (batchLaw I.ranks)) := by
    refine ((h1.indicator hg).add (h2.indicator hg.compl)).congr (.of_forall fun z => ?_)
    simp only [budget,Pi.add_apply,Set.indicator,mem_ofPred_eq,mem_compl_iff,id_eq]
    split_ifs <;> simp only [add_zero,zero_add]
  refine ⟨hi,?_⟩
  rw [← integral_prod _ hi,integral_prod_symm _ hi]
  refine (integral_congr_ae (g:=fun _ => w 1 / 1) ?_).trans (by simp)
  exact hu.mono fun _ hx => budget_eq h hs hx

private theorem fixed_clock (h : I.equations v w) (hr : I.legal r)
    (ht : t ∈ Ioo (0:ℝ) 1)
    (hi : Integrable (fun b => reward I (pick I r t u b)) (batchLaw I.ranks))
    (hj : Integrable (fun b => I.budget v w 1 (I.pre r u b) t) (batchLaw I.ranks)) :
    (∫ b, reward I (pick I r t u b) ∂batchLaw I.ranks) ≤
      ∫ b, I.budget v w 1 (I.pre r u b) t ∂batchLaw I.ranks := by
  have hs : (1:ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one,le_rfl⟩
  have hcost := cost_integrable h hr ht u
  obtain ⟨hg,hgain⟩ := stream hr ht u (quote_meas h hs true t) (quote_nn h hs true t) hcost
  have he := integral_mono_ae (hi.add hcost) (hj.add hg)
    ((sound I t).mono fun _ hb => balance (r:=r) (u:=u) h ht hb rfl)
  simp only [Pi.add_def,integral_add hi hcost,integral_add hj hg] at he
  linarith only [he,hgain]

private theorem average (h : I.equations v w) (hr : I.legal r) : I.earn r ≤ w 1 := by
  let f (z : (ℝ × ℝ) × Batch) := reward I (pick I r z.1.1 z.1.2 z.2)
  have mp := measurePreserving_prodAssoc uniform uniform (batchLaw I.ranks)
  have hi : Integrable f ((uniform.prod uniform).prod (batchLaw I.ranks)) :=
    mp.integrable_comp_of_integrable (payment hr)
  have he : I.earn r = ∫ z, f z ∂(uniform.prod uniform).prod (batchLaw I.ranks) :=
    (mp.integral_comp' (fun z => reward I (I.chosen r z))).symm
  rw [he,integral_prod f hi,integral_prod_symm _ hi.integral_prod_left]
  refine le_trans (integral_mono_ae hi.integral_prod_left.integral_prod_right
    (integrable_const (w 1)) ?_) (by simp)
  have hu : ∀ᵐ u ∂uniform, ∀ᵐ t ∂uniform, Integrable (fun b => f ((t,u),b)) (batchLaw I.ranks) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hi.prod_right_ae)
  filter_upwards [hu,hi.integral_prod_left.prod_left_ae] with u hu hiu
  obtain ⟨hb,he⟩ := budget_integral h hr u
  rw [← he]
  refine integral_mono_ae hiu hb.integral_prod_left ?_
  have ht : ∀ᵐ t ∂uniform, t ∈ Ioo (0:ℝ) 1 := by
    rw [uniform,← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hu,ht,hb.prod_right_ae] with t ht' ht hb'
  exact fixed_clock (u:=u) h hr ht ht' hb'

end RankValue

theorem earn_le (hr : I.legal r) : I.earn r ≤ I.game.V := by
  have hh := RankValue.average I.bellman_eq hr
  rw [W,one_mul] at hh
  exact hh.trans_eq (congrArg Game.V I.phase_one)

end Sharp.IID.Ranked
