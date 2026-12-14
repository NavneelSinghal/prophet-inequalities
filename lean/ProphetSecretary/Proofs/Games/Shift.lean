module

public import ProphetSecretary.Proofs.Games.CutPolicy
import Mathlib.Tactic.Linarith

/-! The shifted finite label game used in at:wait. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Late
open Game
variable {G : Game} {B y : ℝ}

def lowerBy (y x : ℝ) := max (x-y) 0

def shift (G : Game) (y : ℝ) : Game :=
  {G with law := fun i => (G.law i).map (lowerBy y)}

def sampleAt (y : ℝ) : Sample → Sample :=
  Prod.map (fun v i => Prod.map id (lowerBy y) (v i)) id

def report (y : ℝ) (e : Event) : Event :=
  (e.1,source e,if source e = 0 then amount e else lowerBy y (amount e))

theorem lower_meas (y : ℝ) : Measurable (lowerBy y) :=
  (measurable_id.sub measurable_const).max measurable_const

theorem report_meas (y : ℝ) : Measurable (report y) :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk
    (Measurable.ite (measurable_snd.fst (measurableSet_singleton _)) measurable_snd.snd
      ((lower_meas y).comp measurable_snd.snd)))

theorem shift_map (h : G.bounded B) (hy : 0 ≤ y) :
    MeasurePreserving (sampleAt y) G.sample (shift G y).sample := by
  have hc := clocks_prob h
  have := batches_prob h
  have hf (i : ℕ) : MeasurePreserving (Prod.map id (lowerBy y)) (G.clocks i) ((shift G y).clocks i) := by
    have hi : IsProbabilityMeasure (if i ∈ G.active then G.law i else Measure.dirac 0) := by
      split_ifs with he
      · exact (h.2.2.1 i he).1.1
      · infer_instance
    refine ⟨measurable_id.prodMap (lower_meas y),?_⟩
    rw [clocks,← Measure.map_prod_map _ _ measurable_id (lower_meas y),Measure.map_id]
    by_cases ha : i ∈ G.active
    · simp [clocks,shift,ha]
    · simp [clocks,shift,ha,Measure.map_dirac,lowerBy,max_eq_right (neg_nonpos.mpr hy)]
  exact (Cut.mapFamily hf).prod (MeasurePreserving.id (Measure.infinitePi G.batches))

theorem shift_events (G : Game) (y : ℝ) (w : Sample) :
    (shift G y).events (sampleAt y w) = report y '' G.events w := by
  unfold events
  rw [image_union,image_image,image_image]
  simp [report,source,amount,sampleAt,shift,stream]

theorem shift_bounded (h : G.bounded B) (hf : G.active.Finite) (hy : 0 ≤ y) :
    (shift G y).bounded B := by
  have ho (i) (hi : i ∈ G.active) :
      Offer ((shift G y).law i) ∧ ∀ᵐ x ∂(shift G y).law i, x ≤ B := by
    obtain ⟨⟨hi',ha,_⟩,hb⟩ := h.2.2.1 i hi
    have him : IsProbabilityMeasure ((shift G y).law i) :=
      (Measure.isProbabilityMeasure_map_iff (lower_meas y).aemeasurable).mpr hi'
    have hlo : ∀ᵐ x ∂(shift G y).law i, 0 ≤ x :=
      (ae_map_iff (lower_meas y).aemeasurable measurableSet_Ici).mpr (.of_forall fun _ => le_max_right _ _)
    have hhi : ∀ᵐ x ∂(shift G y).law i, x ≤ B := by
      apply (ae_map_iff (lower_meas y).aemeasurable measurableSet_Iic).mpr
      exact hb.mono fun _ hx => max_le ((sub_le_self _ hy).trans hx) h.1
    refine ⟨⟨him,hlo,(integrable_const B).mono' measurable_id.aestronglyMeasurable ?_⟩,hhi⟩
    filter_upwards [hlo,hhi] with x hx hu
    simpa [Real.norm_eq_abs,abs_of_nonneg hx]
  refine ⟨h.1,h.2.1,ho,h.2.2.2.1,h.2.2.2.2.1,fun x hx => ?_⟩
  rw [intensity,add_apply,Measure.sum_apply _ measurableSet_Ioi]
  refine ENNReal.add_lt_top.mpr ⟨(stream_le_intensity G _).trans_lt (h.2.2.2.2.2 x hx),?_⟩
  rw [tsum_eq_sum (s:=hf.toFinset) (fun i hi => by
    rw [ite_eq_right (by simpa [shift] using hi : i ∉ (shift G y).active)];simp)]
  refine ENNReal.sum_lt_top.mpr fun i hi => ?_
  have hi' : i ∈ (shift G y).active := by simpa [shift] using hi
  have := (ho i hi').1.1
  rw [ite_eq_left hi']
  exact measure_lt_top _ _


theorem shift_P (h : G.bounded B) (hf : G.active.Finite) (hy : 0 ≤ y) :
    G.P - y ≤ (shift G y).P := by
  have hp := shift_map h hy
  have hh := shift_bounded h hf hy
  have := sample_prob h
  have hi := hp.integrable_comp_of_integrable (integrable_M hh)
  have he : G.P ≤ (shift G y).P + y := by
    rw [P,P,← integral_pull hp (shift G y).measurable_M,add_assoc]
    apply add_le_add le_rfl
    have hc : (∫ _ : Sample, y ∂G.sample) = y := by simp
    have hi' : Integrable (fun w => (shift G y).M (sampleAt y w)) G.sample := hi
    have hsum := integral_add hi' (integrable_const y)
    rw [hc] at hsum
    rw [← hsum]
    refine integral_mono_ae (integrable_M h) (hi'.add (integrable_const y)) ?_
    filter_upwards [hp.quasiMeasurePreserving.ae (amounts_bounded hh)] with w hw
    apply M_le_of_forall (add_nonneg (M_nonneg _ _) hy)
    intro e he
    have he' : report y e ∈ (shift G y).events (sampleAt y w) :=
      (shift_events G y w).symm ▸ mem_image_of_mem _ he
    have hu := Cut.mem_event_le hw h.1 he'
    apply sub_le_iff_le_add.mp
    refine le_trans ?_ hu
    simp only [report,amount,lowerBy]
    split
    · exact sub_le_self _ hy
    · exact le_max_left _ _
  exact sub_le_iff_le_add.mpr he



def rule (x y u : ℝ) (r : Policy) : Policy := fun z E e =>
  (e.1 ≤ 1-u ∧ y < amount e ∧ earliest r z (report y '' E) (report y e)) ∨
  (1-u < e.1 ∧ x < amount e)

theorem mem_rule (x y u : ℝ) (r : Policy) (z : ℝ) (E : Set Event) (e : Event) :
    e ∈ eligible (rule x y u r) z E ↔ e ∈ E ∧
    ((e.1 ≤ 1-u ∧ y < amount e ∧ report y e ∈ eligible (earliest r) z (report y '' E)) ∨
      (1-u < e.1 ∧ x < amount e)) := by
  have he : report y '' {b ∈ E | b.1 < e.1} =
      {b ∈ report y '' E | b.1 < (report y e).1} := by
    ext b
    constructor
    · rintro ⟨a,⟨ha,ht⟩,rfl⟩
      exact ⟨⟨a,ha,rfl⟩,ht⟩
    · rintro ⟨⟨a,ha,rfl⟩,ht⟩
      exact ⟨a,⟨ha,ht⟩,rfl⟩
  simp only [eligible,rule,mem_ofPred_eq,he]
  constructor
  · rintro ⟨ha,(⟨ht,hv,hr⟩|hl)⟩
    · exact ⟨ha,Or.inl ⟨ht,hv,mem_image_of_mem _ ha,hr⟩⟩
    · exact ⟨ha,Or.inr hl⟩
  · rintro ⟨ha,(⟨ht,hv,_,hr⟩|hl)⟩
    · exact ⟨ha,Or.inl ⟨ht,hv,hr⟩⟩
    · exact ⟨ha,Or.inr hl⟩

theorem finite_events (h : G.bounded B) (hf : G.active.Finite) (hν : G.ν = 0) :
    ∀ᵐ w ∂G.sample, (G.events w).Finite := by
  filter_upwards [Clocks.empty_stream h hν] with w hw
  rw [events,hw,image_empty,union_empty]
  exact hf.image _

theorem legal_rule (h : G.bounded B) (hf : G.active.Finite) (hν : G.ν = 0)
    (hy : 0 ≤ y) {r : Policy} (hr : (shift G y).Legal r) (x u : ℝ) :
    G.Legal (rule x y u r) := by
  have := sample_prob h
  apply legal_of_decisions
  · intro e he
    simp only [candidates,mem_rule,← shift_events,ofPred_and,ofPred_or]
    have ht : Measurable (fun z : ℝ × Sample => (e z.2).1) := he.fst.comp measurable_snd
    have ha : Measurable (fun z : ℝ × Sample => amount (e z.2)) := he.snd.snd.comp measurable_snd
    refine (measurable_snd (G.measurable_event he)).inter
      (((measurableSet_le ht measurable_const).inter
        ((measurableSet_lt measurable_const ha).inter ?_)).union
          ((measurableSet_lt measurable_const ht).inter (measurableSet_lt measurable_const ha)))
    exact measurable_candidates_comp (legal_earliest (G:=shift G y) (H:=shift G y) rfl hr)
      (measurable_id.prodMap (shift_map h hy).measurable)
      ((report_meas y).comp (he.comp measurable_snd))
  · filter_upwards [(measurePreserving_snd (μ:=uniform)).quasiMeasurePreserving.ae
      (finite_events h hf hν)] with z hz hn
    have hm : (G.candidates (rule x y u r) z).Finite := hz.subset (fun _ ha => ha.1)
    obtain ⟨e,he,ht⟩ := exists_min_image _ Prod.fst hm hn
    exact ⟨e,he,ht⟩


end Sharp.PS.Late
