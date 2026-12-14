module

public import ProphetSecretary.Proofs.Games.CutTime

/-! Measurability on all sample arrays for the Mecke integrands.
Adjoin one extra ticket for the inserted event. A unique earliest offer
is determined by its event, even when several tickets describe it. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical Sharp.Cloud
namespace Sharp.PS.Cal
open Game

def choice (G : Game) (E : Set Event) := first (eligible G.optimal 0 E)
def rival (E : Set Event) (a : Event) := maximum (E \ {a})

private abbrev Z := Sample × Event

private def slot : Option Ticket → Z → Event
  | none, z => z.2
  | some i, z => readEvent z.1 i

private theorem slot_meas (i : Option Ticket) : Measurable (slot i) := by
  cases i with
  | none => exact measurable_snd
  | some i => exact (measurable_readEvent i).comp measurable_fst

private def full (G : Game) (z : Z) := insert z.2 (G.events z.1)

private theorem full_enum (G : Game) (z : Z) (e : Event) (he : e ∈ full G z) :
    ∃ i, slot i z = e := by
  rcases he with rfl | he
  · exact ⟨none,rfl⟩
  · obtain ⟨i,_,rfl⟩ := mem_events.mp he
    exact ⟨some i,rfl⟩

private theorem mem_meas (G : Game) {a : Z → Event} (ha : Measurable a) :
    Measurable fun z => a z ∈ G.events z.1 := by
  simp_rw [mem_events]
  refine Measurable.exists fun t => ?_
  exact ((measurableSet_setOfPred.mp (G.measurable_visible t)).comp measurable_fst).and
    (measurableSet_setOfPred.mp (measurableSet_eq_fun
      ((measurable_readEvent t).comp measurable_fst) ha))

private theorem full_meas (G : Game) (i : Option Ticket) :
    Measurable fun z => slot i z ∈ full G z :=
  (measurableSet_setOfPred.mp (measurableSet_eq_fun (slot_meas i) measurable_snd)).or
    (mem_meas G (slot_meas i))

variable {G : Game} {B : ℝ} {E : Sample × Event → Set Event}

private theorem all_meas (hs : ∀ z, E z ⊆ full G z)
    (hm : ∀ i, Measurable fun z => slot i z ∈ E z)
    (P : Z → Event → Prop) (hp : ∀ i, Measurable fun z => P z (slot i z)) :
    Measurable fun z => ∀ e ∈ E z, P z e := by
  have he (z : Z) : (∀ e ∈ E z, P z e) ↔ ∀ i, slot i z ∈ E z → P z (slot i z) := by
    refine ⟨fun h i => h _,fun h e he => ?_⟩
    obtain ⟨i,rfl⟩ := full_enum G z e (hs z he)
    exact h i he
  simp_rw [he]
  exact Measurable.forall fun i => (hm i).imp (hp i)

private theorem max_meas (hs : ∀ z, E z ⊆ full G z)
    (hm : ∀ i, Measurable fun z => slot i z ∈ E z) :
    Measurable fun z => maximum (E z) := by
  let val (i : Option (Option Ticket)) (z : Z) : ℝ := match i with
    | none => 0
    | some i => if slot i z ∈ E z then amount (slot i z) else 0
  have he (z : Z) : maximum (E z) = ⨆ i, val i z := by
    change sSup (insert 0 (amount '' E z)) = sSup (range fun i => val i z)
    congr 1
    ext x
    constructor
    · rintro (rfl | ⟨e,he,rfl⟩)
      · exact ⟨none,rfl⟩
      · obtain ⟨i,rfl⟩ := full_enum G z e (hs z he)
        exact ⟨some i,by simp [val,he]⟩
    · rintro ⟨_|i,rfl⟩
      · exact Or.inl rfl
      · by_cases hi : slot i z ∈ E z
        · exact Or.inr ⟨_,hi,by simp [val,hi]⟩
        · exact Or.inl (by simp [val,hi])
  simp_rw [he]
  refine Measurable.iSup ?_
  rintro (_|i)
  · exact measurable_const
  · exact Measurable.ite (measurableSet_setOfPred.mpr (hm i))
      (slot_meas i).snd.snd measurable_const

theorem measurable_max (G : Game) :
    Measurable (fun z : Sample × Event => maximum (insert z.2 (G.events z.1))) :=
  max_meas (E:=full G) (fun _ => Subset.rfl) (full_meas G)

theorem measurable_rival (G : Game) :
    Measurable (fun z : Sample × Event => rival (G.events z.1) z.2) := by
  apply max_meas (G:=G) (E:=fun z => G.events z.1 \ {z.2}) (fun _ _ h => Or.inr h.1)
  exact fun i => (mem_meas G (slot_meas i)).and
    (measurableSet_setOfPred.mp (measurableSet_eq_fun (slot_meas i) measurable_snd)).not

private theorem first_meas (hs : ∀ z, E z ⊆ full G z)
    (hm : ∀ i, Measurable fun z => slot i z ∈ E z) :
    Measurable fun z => first (E z) := by
  have hi (i : Option Ticket) : Measurable fun z => firstIn (E z) (slot i z) :=
    (hm i).and (all_meas hs hm (fun z e => (slot i z).1 ≤ e.1) fun k =>
      measurableSet_setOfPred.mp (measurableSet_le (slot_meas i).fst (slot_meas k).fst))
  have hu : Measurable fun z => ∃! e, firstIn (E z) e := by
    have he (z : Z) : (∃! e, firstIn (E z) e) ↔
        ∃ i, firstIn (E z) (slot i z) ∧ ∀ k, firstIn (E z) (slot k z) → slot k z = slot i z := by
      constructor
      · rintro ⟨e,he,h⟩
        obtain ⟨i,rfl⟩ := full_enum G z e (hs z he.1)
        exact ⟨i,he,fun _ => h _⟩
      · rintro ⟨i,hi,h⟩
        refine ⟨_,hi,fun e he => ?_⟩
        obtain ⟨k,rfl⟩ := full_enum G z e (hs z he.1)
        exact h k he
    simp_rw [he]
    exact Measurable.exists fun i => (hi i).and (Measurable.forall fun k =>
      (hi k).imp (measurableSet_setOfPred.mp (measurableSet_eq_fun (slot_meas k) (slot_meas i))))
  intro s hsm
  have he (z : Z) : first (E z) ∈ s ↔
      ((∃! e, firstIn (E z) e) ∧ ∃ i, firstIn (E z) (slot i z) ∧ slot i z ∈ s) ∨
      (¬(∃! e, firstIn (E z) e)) ∧ expiry ∈ s := by
    by_cases h : ∃! e, firstIn (E z) e
    · rw [first,dite_eq_left h]
      have hx := h.exists.choose_spec
      obtain ⟨i,hi⟩ := full_enum G z _ (hs z hx.1)
      refine ⟨fun hy => Or.inl ⟨h,i,hi.symm ▸ hx,hi.symm ▸ hy⟩,?_⟩
      rintro (⟨_,k,hk,hks⟩|⟨hn,_⟩)
      · rwa [h.unique hx hk]
      · exact (hn h).elim
    · simp [first,h]
  change MeasurableSet {z | first (E z) ∈ s}
  simp_rw [he]
  exact measurableSet_setOfPred.mpr ((hu.and (Measurable.exists fun i =>
    (hi i).and (measurableSet_setOfPred.mp (slot_meas i hsm)))).or (hu.not.and measurable_const))

theorem measurable_choice (h : G.bounded B) (hb : G.bonus = 0) :
    Measurable (fun z : Sample × Event => choice G (insert z.2 (G.events z.1))) := by
  apply first_meas (G:=G) (E:=fun z => eligible G.optimal 0 (full G z)) (fun _ _ h => h.1)
  intro k
  let a := slot k
  have ha := slot_meas k
  have hp : Measurable (fun z i => i+1 ≠ source (a z) ∧
      ∀ b ∈ {b ∈ full G z | b.1 < (a z).1}, source b ≠ i+1) := by
    refine Measurable.of_eval fun i => ?_
    have hj : Measurable (fun z => i+1 = source (a z)) :=
      measurableSet_setOfPred.mp (measurableSet_eq_fun measurable_const ha.snd.fst)
    refine hj.not.and (all_meas (G:=G) (E:=fun z => {b ∈ full G z | b.1 < (a z).1})
      (fun _ _ h => h.1) (fun i => (full_meas G i).and
        (measurableSet_setOfPred.mp (measurableSet_lt (slot_meas i).fst ha.fst)))
      (fun _ b => source b ≠ i+1) ?_)
    exact fun j => (measurableSet_setOfPred.mp
      (measurableSet_eq_fun (slot_meas j).snd.fst measurable_const)).not
  have hr : Measurable (fun z => 1 - (a z).1) := measurable_const.sub ha.fst
  have hv := (Cut.measurable_v h hb).comp (hp.prodMk hr)
  exact (full_meas G k).and (measurableSet_setOfPred.mp (measurableSet_lt hv ha.snd.snd))

end Sharp.PS.Cal
