module

public import ProphetSecretary.Proofs.Games.Next

/-! Continuation after an observed first event. A positive residual clock
ensures the inserted event is in the decision history, even on arrays with
other clocks outside the usual interval. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Next
open Game

def follows (e : Event) (r : Policy) : Policy :=
  fun u E a => 0 < a.1 ∧ r u (insert e (advance e.1 '' E)) (advance e.1 a)

variable {e a b : Event} {r : Policy} {u : ℝ} {E : Set Event}

private lemma later_than (ht : e.1 ∈ Ioo (0:ℝ) 1) (ha : 0 < a.1) :
    e.1 < (advance e.1 a).1 :=
  lt_add_of_pos_right _ (mul_pos (sub_pos.mpr ht.2) ha)

private lemma advance_le (ht : e.1 ∈ Ioo (0:ℝ) 1) :
    (advance e.1 a).1 ≤ (advance e.1 b).1 ↔ a.1 ≤ b.1 := by
  simp only [advance,add_le_add_iff_left,mul_le_mul_iff_right₀ (sub_pos.mpr ht.2)]

private lemma advance_inj (ht : e.1 ∈ Ioo (0:ℝ) 1) : Function.Injective (advance e.1) := by
  rintro ⟨t,i,x⟩ ⟨s,j,y⟩
  simp [advance,source,amount,(sub_pos.mpr ht.2).ne']

theorem mem_follows (ht : e.1 ∈ Ioo (0:ℝ) 1) :
    a ∈ eligible (follows e r) u E ↔ a ∈ E ∧ 0 < a.1 ∧
      advance e.1 a ∈ eligible r u (insert e (advance e.1 '' E)) := by
  have hist (ha : 0 < a.1) :
      {b ∈ insert e (advance e.1 '' E) | b.1 < (advance e.1 a).1} =
        insert e (advance e.1 '' {b ∈ E | b.1 < a.1}) := by
    ext b
    constructor
    · rintro ⟨rfl | ⟨b,hb,rfl⟩,h⟩
      · exact mem_insert _ _
      · exact Or.inr ⟨b,⟨hb,lt_of_not_ge (fun he => h.not_ge ((advance_le ht).mpr he))⟩,rfl⟩
    · rintro (rfl | ⟨b,⟨hb,hba⟩,rfl⟩)
      · exact ⟨mem_insert _ _,later_than ht ha⟩
      · exact ⟨Or.inr ⟨b,hb,rfl⟩,lt_of_not_ge fun h => hba.not_ge ((advance_le ht).mp h)⟩
  constructor
  · rintro ⟨ha,hp,hr⟩
    exact ⟨ha,hp,Or.inr ⟨a,ha,rfl⟩,by rw [hist hp]; exact hr⟩
  · rintro ⟨ha,hp,_,hr⟩
    exact ⟨ha,hp,by rw [hist hp] at hr; exact hr⟩

private lemma empty_history (ht : e.1 ∈ Ioo (0:ℝ) 1)
    (hE : ∀ a ∈ E, a.1 ∈ Ioc (0:ℝ) 1) :
    {a ∈ insert e (advance e.1 '' E) | a.1 < e.1} = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro _ ⟨rfl | ⟨a,ha,rfl⟩,h⟩
  · exact h.false
  · exact h.not_ge (later_than ht (hE _ ha).1).le

theorem score_accept (G : Game) (ht : e.1 ∈ Ioo (0:ℝ) 1)
    (hE : ∀ a ∈ E, a.1 ∈ Ioc (0:ℝ) 1) (hr : r u ∅ e) :
    G.score (first (eligible r u (insert e (advance e.1 '' E)))) = G.score e := by
  let F := eligible r u (insert e (advance e.1 '' E))
  have he : firstIn F e := by
    refine ⟨⟨mem_insert _ _,by rw [empty_history ht hE]; exact hr⟩,?_⟩
    rintro b ⟨rfl | ⟨a,ha,rfl⟩,_⟩
    · exact le_rfl
    · exact (later_than ht (hE _ ha).1).le
  have hu : ∃! b, firstIn F b := by
    refine ⟨e,he,?_⟩
    rintro b hb
    rcases hb.1.1 with h | ⟨a,ha,rfl⟩
    · exact h
    · exact ((later_than ht (hE _ ha).1).not_ge (hb.2 _ he.1)).elim
  rw [first,dite_eq_left hu,hu.unique hu.exists.choose_spec he]

theorem eligible_follows (ht : e.1 ∈ Ioo (0:ℝ) 1) (hE : ∀ a ∈ E, a.1 ∈ Ioc (0:ℝ) 1)
    (hr : ¬r u ∅ e) :
    eligible r u (insert e (advance e.1 '' E)) = advance e.1 '' eligible (follows e r) u E := by
  ext b
  constructor
  · intro hb
    rcases hb.1 with rfl | ⟨a,ha,rfl⟩
    · exact (hr (by simpa only [empty_history ht hE] using hb.2)).elim
    · exact ⟨a,(mem_follows ht).mpr ⟨ha,(hE a ha).1,hb⟩,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact ((mem_follows ht).mp ha).2.2

/-- This also handles tied minima and missing minima. In both cases the
first-event convention selects expiry in both clocks. -/
private lemma score_advance (G : Game) (ht : e.1 ∈ Ioo (0:ℝ) 1)
    (hE : ∀ a ∈ E, a.1 ∈ Ioc (0:ℝ) 1) :
    G.score (first (advance e.1 '' E)) = G.J * e.1 + (rest G e).score (first E) := by
  have he : ∀ a, firstIn (advance e.1 '' E) (advance e.1 a) ↔ firstIn E a := by
    intro a
    constructor
    · rintro ⟨⟨b,hb,h⟩,hm⟩
      exact ⟨advance_inj ht h ▸ hb,fun b hb => (advance_le ht).mp (hm _ ⟨b,hb,rfl⟩)⟩
    · rintro ⟨ha,hm⟩
      refine ⟨⟨a,ha,rfl⟩,?_⟩
      rintro _ ⟨b,hb,rfl⟩
      exact (advance_le ht).mpr (hm _ hb)
  by_cases hu : ∃! a, firstIn E a
  · let a := hu.exists.choose
    have ha : firstIn E a := hu.exists.choose_spec
    have ha' := (he a).mpr ha
    have hu' : ∃! b, firstIn (advance e.1 '' E) b := by
      refine ⟨_,ha',fun b hb => ?_⟩
      obtain ⟨x,hx,rfl⟩ := hb.1
      exact congrArg _ (hu.unique ((he x).mp hb) ha)
    rw [first,dite_eq_left hu',hu'.unique hu'.exists.choose_spec ha',first,dite_eq_left hu]
    have h1 := (hE _ ha.1).2
    have h2 : (advance e.1 a).1 ≤ 1 := by
      change e.1+(1-e.1)*a.1 ≤ 1
      linarith only [mul_le_of_le_one_right (sub_pos.mpr ht.2).le h1]
    have hn (b : Event) (hb : b.1 ≤ 1) : b ≠ expiry := by
      rintro rfl; norm_num [expiry] at hb
    change G.score (advance e.1 a) = G.J * e.1 + (rest G e).score a
    rw [score,score,elapsed,elapsed,min_eq_right h2,min_eq_right h1,
      ind,ind,ite_eq_right (hn _ h2),ite_eq_right (hn _ h1)]
    simp only [advance,amount,rest,Game.subset,without]
    ring
  · have hu' : ¬∃! b, firstIn (advance e.1 '' E) b := by
      intro hx
      obtain ⟨a,_,ha⟩ := hx.exists.choose_spec.1
      have ha' : firstIn E a := (he a).mp (ha.symm ▸ hx.exists.choose_spec)
      exact hu ⟨a,ha',fun b hb => advance_inj ht (hx.unique ((he b).mpr hb) ((he a).mpr ha'))⟩
    rw [first,dite_eq_right hu',first,dite_eq_right hu,score_expiry,score_expiry]
    simp only [rest,Game.subset,without]
    ring

theorem score_follows (G : Game) (ht : e.1 ∈ Ioo (0:ℝ) 1)
    (hE : ∀ a ∈ E, a.1 ∈ Ioc (0:ℝ) 1) (hr : ¬r u ∅ e) :
    G.score (first (eligible r u (insert e (advance e.1 '' E)))) =
      G.J * e.1 + (rest G e).score (first (eligible (follows e r) u E)) := by
  rw [eligible_follows ht hE hr]
  exact score_advance G ht (fun a ha => hE a ha.1)

end Sharp.PS.Next
