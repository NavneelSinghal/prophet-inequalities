module

public import ProphetSecretary.Proofs.Games.SlotsTransfer

/-! Rejecting zero offers for the finite-count case of ps/at.tex,
Lemma lem:slope. After the first acceptable offer, the new policy makes
no more selections. If that first offer has value zero, it waits to expiry. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical ENNReal Sharp.Cloud

namespace Sharp.Game

variable {G : Game} {B : ℝ} {r : Policy}

private def positiveEarliest (r : Policy) : Policy :=
  fun u E e => earliest r u E e ∧ 0 < amount e

private theorem mem_positiveEarliest (r : Policy) (u : ℝ) (E : Set Event) (e : Event) :
    e ∈ eligible (positiveEarliest r) u E ↔ e ∈ eligible (earliest r) u E ∧ 0 < amount e :=
  and_assoc.symm

private theorem first_positiveEarliest {u : ℝ} {E : Set Event} {e : Event}
    (he : e ∈ eligible (positiveEarliest r) u E) :
    firstIn (eligible (positiveEarliest r) u E) e := by
  have hf := (mem_earliest _ _ _ _).mp ((mem_positiveEarliest _ _ _ _).mp he).1
  exact ⟨he,fun b hb => hf.2 b ((mem_earliest _ _ _ _).mp
    ((mem_positiveEarliest _ _ _ _).mp hb).1).1⟩

private theorem legal_positiveEarliest (hr : G.Legal r) : G.Legal (positiveEarliest r) := by
  apply legal_of_decisions
  · intro e he
    simp only [candidates,mem_positiveEarliest,ofPred_and]
    exact ((legal_earliest (G := G) (H := G) rfl hr).2.1 e he).inter
      (measurableSet_lt measurable_const (he.snd.snd.comp measurable_snd))
  · exact .of_forall fun _ ⟨e,he⟩ => ⟨e,first_positiveEarliest he⟩

private theorem score_positiveEarliest (h : G.bounded B) (hb : G.bonus = 0)
    (r : Policy) (z : ℝ × Sample) (hi : (G.events z.2).InjOn Prod.fst) :
    G.score (G.play r z) ≤ G.score (G.play (positiveEarliest r) z) := by
  let A := G.candidates (positiveEarliest r) z
  let E := G.candidates r z
  change G.score (first E) ≤ G.score (first A)
  by_cases hn : A.Nonempty
  · obtain ⟨e,he⟩ := hn
    have ha : firstIn A e := first_positiveEarliest he
    have hf : firstIn E e :=
      (mem_earliest _ _ _ _).mp ((mem_positiveEarliest _ _ _ _).mp he).1
    rw [PS.Slots.first_eq_of_inj (hi.mono (show A ⊆ _ from fun _ hm => hm.1)) ha,
      PS.Slots.first_eq_of_inj (hi.mono (show E ⊆ _ from fun _ hm => hm.1)) hf]
  have ha : first A = expiry := by
    simp [not_nonempty_iff_eq_empty.mp hn,first,firstIn]
  rw [ha,first]
  split_ifs with hu
  · have hm : amount hu.exists.choose ≤ 0 := by
      exact le_of_not_gt fun hp => hn ⟨_,(mem_positiveEarliest _ _ _ _).mpr
        ⟨(mem_earliest _ _ _ _).mpr hu.exists.choose_spec,hp⟩⟩
    rw [score_expiry,score,hb,zero_mul,add_zero,add_zero]
    exact (add_le_of_nonpos_left hm).trans (mul_le_of_le_one_right h.2.1 (min_le_left _ _))
  · exact le_rfl

theorem reject_zero (h : G.bounded B) (hb : G.bonus = 0) {r : Policy} (hr : G.Legal r) :
    ∃ r' : Policy, G.Legal r' ∧ G.value r ≤ G.value r' ∧
      ∀ᵐ z ∂uniform.prod G.sample, G.play r' z = expiry ∨ 0 < amount (G.play r' z) := by
  have := sample_prob h
  have hl := legal_positiveEarliest hr
  refine ⟨positiveEarliest r,hl,?_,?_⟩
  · refine integral_mono_ae (integrable_score h hr) (integrable_score h hl) ?_
    exact ((measurePreserving_snd (μ := uniform)).quasiMeasurePreserving.ae
      (times_distinct h)).mono fun z hi => score_positiveEarliest h hb r z hi
  · refine .of_forall fun z => ?_
    unfold play first
    split_ifs with hu
    · exact Or.inr hu.exists.choose_spec.1.2.2
    · exact Or.inl rfl

end Sharp.Game
