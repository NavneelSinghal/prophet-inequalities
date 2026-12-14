module

public import ProphetSecretary.Proofs.Games.TrialMeas

/-! Selection of an inserted trial offer. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Cal
open Game

def Match (G : Game) (j : ℕ) := ∀ x > 0, supports (G.marks j) x →
  G.R j x = c * prob G.sample (fun w => G.rivals j w < x) ∧
  G.R j x = c * prob G.sample (fun w => G.rivals j w ≤ x)

/-- Inserting an offer leaves the decisions before its clock unchanged.
At that clock, its own source is excluded from the continuation price. -/
theorem picked_insert (G : Game) {w : Sample} {U : Set Event} {j : ℕ} {t x : ℝ} (ht : t ∈ Ioc (0:ℝ) 1)
    (he : U = insert (t,j,x) {a ∈ G.events w | j = 0 ∨ source a ≠ j})
    (hn : (t,j,x) ∉ {a ∈ G.events w | j = 0 ∨ source a ≠ j})
    (hu : (U).InjOn Prod.fst) :
    first (eligible G.optimal 0 U) = (t,j,x) ↔ G.H j t w ∧ G.W j t w < x := by
  let E := {a ∈ G.events w | j = 0 ∨ source a ≠ j}
  let e : Event := (t,j,x)
  have he' : e ∈ U := he.symm ▸ mem_insert _ _
  have sub : E ⊆ U := he.symm ▸ subset_insert _ _
  have hist (a : Event) (ha : a.1 ≤ t) :
      {b ∈ U | b.1 < a.1} = {b ∈ E | b.1 < a.1} := by
    ext b
    constructor
    · rintro ⟨hb,hlt⟩
      rw [he] at hb
      exact ⟨hb.resolve_left (by rintro rfl; exact ha.not_gt hlt),hlt⟩
    · exact fun hb => ⟨sub hb.1,hb.2⟩
  have hw : G.price {b ∈ U | b.1 < e.1} e = G.W j t w := by
    rw [hist e le_rfl,withheld_price]
    have hr : remaining e = 1-t := by
      exact (congrArg (max (0:ℝ)) (min_eq_right (sub_le_self 1 ht.1.le))).trans
        (max_eq_right (sub_nonneg.mpr ht.2))
    rw [hr,W]
    congr 1
    ext i
    change (i ∈ G.active ∧ i+1 ≠ j ∧ (i+1 = j ∨ t ≤ (w.1 i).1)) ↔
      (i ∈ G.active ∧ i+1 ≠ j) ∧ t < (w.1 i).1
    constructor
    · rintro ⟨hi,hj,hl⟩
      refine ⟨⟨hi,hj⟩,(hl.resolve_left hj).lt_of_ne fun h => ?_⟩
      have ha : ((w.1 i).1,i+1,(w.1 i).2) ∈ E := ⟨.inl ⟨i,hi,rfl⟩,.inr hj⟩
      apply hn
      change e ∈ E
      rw [hu he' (sub ha) h]
      exact ha
    · exact fun hh => ⟨hh.1.1,hh.1.2,.inr hh.2.le⟩
  have hcrit : e ∈ eligible G.optimal 0 (U) ↔ G.W j t w < x := by
    simp only [eligible,mem_ofPred_eq,optimal,he',true_and,hw]
    rfl
  have hiff (a : Event) (ha : a.1 < t) :
      a ∈ eligible G.optimal 0 (U) ↔ a ∈ eligible G.optimal 0 E := by
    have hm : a ∈ U ↔ a ∈ E := by
      rw [he,mem_insert_iff,or_iff_right (show a ≠ (t,j,x) by rintro rfl; exact lt_irrefl _ ha)]
    simp only [eligible,mem_ofPred_eq,hm,hist a ha.le]
  constructor
  · intro hp
    have hfirst : firstIn (eligible G.optimal 0 (U)) e := by
      change first (eligible G.optimal 0 (U)) = e at hp
      unfold first at hp
      split at hp
      · rename_i h
        exact hp ▸ h.exists.choose_spec
      · have htt : (2:ℝ) = t := congrArg Prod.fst hp
        exact False.elim ((not_le_of_gt (one_lt_two : (1:ℝ) < 2)) (htt.symm ▸ ht.2))
    exact ⟨fun a ha => le_of_not_gt fun hlt => hlt.not_ge
      (hfirst.2 a ((hiff a hlt).mpr ha)),hcrit.mp hfirst.1⟩
  · rintro ⟨hh,hx⟩
    have hf : firstIn (eligible G.optimal 0 (U)) e :=
      ⟨hcrit.mpr hx,fun a ha => le_of_not_gt fun hlt =>
        hlt.not_ge (hh a ((hiff a hlt).mp ha))⟩
    have huniq : ∃! a, firstIn (eligible G.optimal 0 (U)) a :=
      ⟨e,hf,fun a ha => hu ha.1.1 he' (le_antisymm (ha.2 _ hf.1) (hf.2 _ ha.1))⟩
    change first (eligible G.optimal 0 (U)) = e
    rw [first,dite_eq_left huniq]
    exact huniq.unique huniq.exists.choose_spec hf

end Sharp.PS.Cal
