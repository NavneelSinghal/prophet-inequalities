module

public import ProphetSecretary.Proofs.Games.NextSplit
public import ProphetSecretary.Proofs.Games.NextBatch
import ProphetSecretary.Proofs.IID.Insertion

/-! The stream contribution to the first arrival decomposition. The finite
Poisson insertion identity applies with the label array held fixed. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Sharp.Cloud

namespace Sharp.PS.Next
open Game Cloud

variable {G : Game} {B : ℝ} {f : Test}

private theorem first_point_meas (hf : Obs G f) :
    Measurable (fun z : Draw × Point => firstTerm f (offers G z.1) (point 0 z.2)) := by
  have he (z : Draw × Point) :
      (∀ a ∈ offers G z.1, (point 0 z.2).1 ≤ a.1) ↔
      ∀ i, G.visible (encode z.1) i → z.2.1 ≤ (readEvent (encode z.1) i).1 := by
    rw [← events_encode]
    constructor
    · exact fun h i hi => h _ (mem_events.mpr ⟨i,hi,rfl⟩)
    · intro h a ha
      obtain ⟨i,hi,rfl⟩ := mem_events.mp ha
      exact h i hi
  unfold firstTerm
  refine Measurable.ite ?_ ((show Measurable _ from hf).comp measurable_fst) measurable_const
  simp_rw [he]
  rw [measurableSet_setOfPred]
  have hw : Measurable (fun z : Draw × Point => encode z.1) := measurable_encode.comp measurable_fst
  exact Measurable.forall fun i =>
    (measurableSet_setOfPred.mp (hw (G.measurable_visible i))).imp
      (measurableSet_setOfPred.mp (measurableSet_le measurable_snd.fst
        ((measurable_readEvent i).comp hw).fst))

theorem stream_meas (hf : Obs G f) : Measurable (streamTerm G f) := by
  let g (i : ℕ) (w : Draw) := firstTerm f (offers G w) (point 0 (w.2.2 i))
  have hg (i : ℕ) : Measurable (g i) := (first_point_meas hf).comp
    (measurable_id.prodMk ((measurable_pi_apply i).comp measurable_snd.snd))
  have hm : Measurable (fun z : ℕ × Draw => ∑ i ∈ Finset.range z.1, g i z.2) :=
    measurable_from_prod_countable_right fun n =>
      Finset.measurable_fun_sum (Finset.range n) (f:=g) fun i _ => hg i
  exact hm.comp (measurable_snd.fst.prodMk measurable_id)

private def insertDraw (w : Draw) (p : Point) : Draw :=
  (w.1,w.2.1+1,Function.update w.2.2 w.2.1 p)

private theorem insertDraw_meas : Measurable (Function.uncurry insertDraw) := by
  have hn : Measurable (fun z : Draw × Point => z.1.2.1 + 1) :=
    (measurable_of_countable Nat.succ).comp measurable_fst.snd.fst
  have hu : Measurable (fun z : Draw × Point => Function.update z.1.2.2 z.1.2.1 z.2) := by
    refine Measurable.of_eval fun i => ?_
    simp only [Function.update_apply]
    exact Measurable.ite (measurableSet_eq_fun measurable_const measurable_fst.snd.fst)
      measurable_snd ((measurable_pi_apply i).comp measurable_fst.snd.snd)
  exact measurable_fst.fst.prodMk (hn.prodMk hu)

private theorem insert_offers (G : Game) (w : Draw) (p : Point) :
    offers G (insertDraw w p) = insert (point 0 p) (offers G w) := by
  simp only [offers,insertDraw,pointsOf,cloud_update,image_insert_eq,union_insert]
  rfl

private def insertedTerm (G : Game) (f : Test) (w : Draw) (p : Point) : ℝ≥0∞ :=
  firstTerm f (insert (point 0 p) (offers G w)) (point 0 p)

private theorem inserted_meas (hf : Obs G f) : Measurable (Function.uncurry (insertedTerm G f)) := by
  change Measurable (fun z : Draw × Point => insertedTerm G f z.1 z.2)
  simp only [insertedTerm,← insert_offers]
  exact (first_point_meas hf).comp (insertDraw_meas.prodMk measurable_snd)

private theorem stream_insert (h : G.bounded B) (hν : G.ν univ < ⊤) (hf : Obs G f) :
    (∫⁻ w, streamTerm G f w ∂Next.law G) =
      ∫⁻ p, ∫⁻ w, insertedTerm G f w p ∂Next.law G ∂uniform.prod G.ν := by
  have := clocks_prob h
  have : IsFiniteMeasure G.ν := ⟨hν⟩
  refine IID.Ranked.with_background (Measure.infinitePi G.clocks) (batchLaw G.ν)
    (uniform.prod G.ν) _ _ (stream_meas hf) (inserted_meas hf) ?_
  intro a
  let E := (fun i => ((a i).1,i+1,(a i).2)) '' G.active
  let F (C : Set Point) (p : Point) := firstTerm f (E ∪ point 0 '' C) (point 0 p)
  have he (b : Batch) (p : Point) :
      F (insert p (cloud b)) p = insertedTerm G f (a,b) p := by
    unfold F
    rw [image_insert_eq,union_insert]
    rfl
  have hm : Measurable (fun z : Batch × Point => F (cloud z.1) z.2) :=
    (first_point_meas hf).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hi : Measurable (fun z : Batch × Point => F (insert z.2 (cloud z.1)) z.2) := by
    simp_rw [he]
    exact (inserted_meas hf).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hh := mecke G.ν F hm hi
  simp_rw [he] at hh
  exact hh

/-- A fresh uniform time avoids all the stored times, including positions
past the end of the batch. -/
private theorem fresh_time (h : G.bounded B) (hν : G.ν univ < ⊤) :
    ∀ᵐ p ∂uniform.prod G.ν, ∀ᵐ w ∂Next.law G, ∀ a ∈ offers G w, p.1 ≠ a.1 := by
  have := law_prob h hν
  have : IsFiniteMeasure G.ν := ⟨hν⟩
  have : NullSingletonClass uniform := by unfold uniform; infer_instance
  have ht (i : Ticket) : ∀ᵐ p ∂uniform.prod G.ν, ∀ᵐ w ∂Next.law G,
      p.1 ≠ (readEvent (encode w) i).1 := by
    refine (Measure.ae_ae_comm (p:=fun (p : Point) w => p.1 ≠ (readEvent (encode w) i).1)
      (measurableSet_eq_fun measurable_fst.fst
        ((measurable_readEvent i).comp (measurable_encode.comp measurable_snd)).fst).compl).mpr ?_
    exact .of_forall fun w => Measure.quasiMeasurePreserving_fst.ae
      (uniform.ae_ne (readEvent (encode w) i).1)
  filter_upwards [ae_all_iff.mpr ht] with p hp
  filter_upwards [ae_all_iff.mpr hp] with w hw a ha
  rw [← events_encode] at ha
  obtain ⟨i,_,rfl⟩ := mem_events.mp ha
  exact hw i

theorem stream_eq (h : G.bounded B) (hν : G.ν univ < ⊤) (hf : Obs G f) :
    (∫⁻ w, streamTerm G f w ∂Next.law G) = earliestPart G f 0 := by
  have h0 : G.without 0 = G := by simp [without]
  rw [stream_insert h hν hf,earliestPart,h0,marks]
  apply lintegral_congr_ae
  filter_upwards [fresh_time h hν] with p hp
  unfold onAfter
  rw [← lintegral_indicator ((afterLabels_meas G _).prod (afterBatch_meas _))]
  apply lintegral_congr_ae
  filter_upwards [hp] with w hw
  have he : (∀ a ∈ insert (point 0 p) (offers G w), (point 0 p).1 ≤ a.1) ↔
      w ∈ afterLabels G (point 0 p).1 ×ˢ afterBatch (point 0 p).1 := by
    constructor
    · intro ha
      have hh (a) (ha' : a ∈ offers G w) : p.1 < a.1 :=
        (ha a (Or.inr ha')).lt_of_ne (hw a ha')
      exact ⟨fun i hi => hh _ (Or.inl ⟨i,hi,rfl⟩),fun x hx => hh _ (Or.inr ⟨x,hx,rfl⟩)⟩
    · rintro ⟨hl,hs⟩ _ (rfl|⟨i,hi,rfl⟩|⟨x,hx,rfl⟩)
      · exact le_rfl
      · exact (hl i hi).le
      · exact (hs x hx).le
  simp only [insertedTerm,firstTerm,he,Set.indicator]

end Sharp.PS.Next
