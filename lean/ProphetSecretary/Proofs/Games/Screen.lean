module

public import ProphetSecretary.Proofs.Games.SlotsCopy
public import ProphetSecretary.Proofs.Games.SlotsSuperpose
public import ProphetSecretary.Proofs.Finite.Clocks

/-! A rule can hide a measurable set of stream marks while keeping every
individual label. The filtering always acts on the observed history. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter ProbabilityTheory
open scoped Classical ENNReal Sharp.Cloud

namespace Sharp.Game

def keepMark (D : Set ℝ) (e : Event) := source e ≠ 0 ∨ amount e ∈ D

def screen (D : Set ℝ) (r : Policy) : Policy :=
  fun u E e => keepMark D e ∧ r u {b ∈ E | keepMark D b} e

theorem eligible_screen (D : Set ℝ) (r : Policy) (u : ℝ) (E : Set Event) :
    eligible (screen D r) u E = eligible r u {e ∈ E | keepMark D e} := by
  have he (e : Event) : {b ∈ {b ∈ E | b.1 < e.1} | keepMark D b} =
      {b ∈ {b ∈ E | keepMark D b} | b.1 < e.1} := by
    ext b
    simp only [mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  unfold eligible screen
  simp_rw [he]
  ext
  simp only [mem_ofPred_eq,and_assoc]

def screenBatch (D : Set ℝ) (i : ℕ) (b : Batch) : Batch :=
  (if i < b.1 ∧ (b.2 i).2 ∈ D then 1 else 0, fun _ => b.2 i)

def screenSample (D : Set ℝ) (ω : Sample) : Sample :=
  (ω.1,fun k => screenBatch D k.unpair.2 (ω.2 k.unpair.1))

theorem measurable_screenSample {D : Set ℝ} (hd : MeasurableSet D) :
    Measurable (screenSample D) := by
  have hm (i : ℕ) : Measurable (screenBatch D i) := by
    exact (Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter
      (((measurable_pi_apply i).comp measurable_snd).snd hd)) measurable_const
      measurable_const).prodMk (Measurable.of_eval fun _ =>
        (measurable_pi_apply i).comp measurable_snd)
  exact measurable_fst.prodMk (Measurable.of_eval fun k =>
    (hm k.unpair.2).comp ((measurable_pi_apply k.unpair.1).comp measurable_snd))

theorem mem_screen {D : Set ℝ} {ω : Sample} {p : ℝ × ℝ} :
    p ∈ stream (screenSample D ω) ↔ p ∈ stream ω ∧ p.2 ∈ D := by
  constructor
  · intro hp
    obtain ⟨k,i,hi,rfl⟩ := mem_iUnion.mp hp
    change i < (if k.unpair.2 < (ω.2 k.unpair.1).1 ∧
      ((ω.2 k.unpair.1).2 k.unpair.2).2 ∈ D then 1 else 0) at hi
    split at hi
    next ht => exact ⟨mem_iUnion.mpr ⟨_,_,ht.1,rfl⟩,ht.2⟩
    next => omega
  · rintro ⟨hp,hd⟩
    obtain ⟨k,i,hi,rfl⟩ := mem_iUnion.mp hp
    change i < (ω.2 k).1 at hi
    refine mem_iUnion.mpr ⟨Nat.pair k i,0,?_,?_⟩ <;> simp [screenSample,screenBatch,hd,hi]

theorem events_screen (D : Set ℝ) (G : Game) (ω : Sample) :
    G.events (screenSample D ω) = {e ∈ G.events ω | keepMark D e} := by
  ext e
  constructor
  · rintro (⟨i,hi,rfl⟩|⟨p,hp,rfl⟩)
    · exact ⟨Or.inl ⟨i,hi,rfl⟩,Or.inl (Nat.succ_ne_zero _)⟩
    · exact ⟨Or.inr ⟨_,(mem_screen.mp hp).1,rfl⟩,Or.inr (mem_screen.mp hp).2⟩
  · rintro ⟨⟨i,hi,rfl⟩|⟨p,hp,rfl⟩,hd⟩
    · exact Or.inl ⟨_,hi,rfl⟩
    · exact Or.inr ⟨_,mem_screen.mpr ⟨hp,hd.resolve_left (not_not.mpr rfl)⟩,rfl⟩

theorem legal_screen {G H : Game} (ha : G.active = H.active) {D : Set ℝ} (hd : MeasurableSet D)
    {r : Policy} (hr : H.Legal r) : G.Legal (screen D (earliest r)) := by
  have he (z : ℝ × Sample) : G.candidates (screen D (earliest r)) z =
      H.candidates (earliest r) (z.1,screenSample D z.2) := by
    unfold candidates
    rw [eligible_screen,← events_screen]
    simp [events,ha]
  refine legal_of_decisions ?_ (.of_forall fun z hn => ?_)
  · intro e hm
    simp_rw [he]
    exact measurable_candidates_comp (legal_earliest (G := H) rfl hr)
      (measurable_fst.prodMk ((measurable_screenSample hd).comp measurable_snd))
      (hm.comp measurable_snd)
  · rw [he] at hn ⊢
    obtain ⟨e,he⟩ := hn
    exact ⟨e,he,fun b hb => (mem_earliest _ _ _ _ |>.mp he).2 b
      (mem_earliest _ _ _ _ |>.mp hb).1⟩

end Sharp.Game
