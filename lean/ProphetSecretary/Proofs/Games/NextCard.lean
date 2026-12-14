module

public import ProphetSecretary.Proofs.Games.NextSplit

/-! Counting distinct offers gives a measurable truncation of the stopping
recursion, including on exceptional draws with coincident batch points. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical Sharp.Cloud

namespace Sharp.PS.Next
open Game

theorem offers_finite {G : Game} (hf : G.active.Finite) (w : Draw) :
    (offers G w).Finite :=
  (hf.image _).union (((finite_Iio w.2.1).image w.2.2).image _)

private lemma card_witness (G : Game) (n : ℕ) (w : Draw) :
    (n : ℕ∞) ≤ (offers G w).encard ↔ ∃ f : Fin n → Ticket,
      (∀ i, G.visible (encode w) (f i)) ∧
        Function.Injective (fun i => readEvent (encode w) (f i)) := by
  rw [← events_encode,le_encard_iff_exists_fin_injective]
  constructor
  · rintro ⟨g,hg,hi⟩
    choose f hf he using fun i => mem_events.mp (hg i)
    exact ⟨f,hf,by simpa only [he] using hi⟩
  · rintro ⟨f,hf,hi⟩
    exact ⟨_,fun i => mem_events.mpr ⟨_,hf i,rfl⟩,hi⟩

private lemma measurable_ge (G : Game) (n : ℕ) :
    MeasurableSet {w | (n : ℕ∞) ≤ (offers G w).encard} := by
  have he (i : Ticket) : Measurable (fun w => readEvent (encode w) i) :=
    (measurable_readEvent i).comp measurable_encode
  simp_rw [card_witness]
  rw [measurableSet_setOfPred]
  refine Measurable.exists fun f => Measurable.and (Measurable.forall fun i => ?_) ?_
  · exact measurableSet_setOfPred.mp (measurable_encode (G.measurable_visible (f i)))
  · change Measurable (fun w => ∀ i j,
      readEvent (encode w) (f i) = readEvent (encode w) (f j) → i = j)
    exact Measurable.forall fun i => Measurable.forall fun j =>
      (measurableSet_setOfPred.mp (measurableSet_eq_fun (he (f i)) (he (f j)))).imp
        measurable_const

theorem measurable_card (G : Game) : Measurable (fun w : Draw => (offers G w).ncard) := by
  have hm : Measurable (fun w => (offers G w).encard) := by
    refine ENat.measurable_iff.mpr fun n => ?_
    have he : (fun w => (offers G w).encard) ⁻¹' {(n : ℕ∞)} =
        {w | (n : ℕ∞) ≤ (offers G w).encard} ∩
        {w | ((n+1 : ℕ) : ℕ∞) ≤ (offers G w).encard}ᶜ := by
      ext w
      simp only [mem_preimage,mem_singleton_iff,mem_inter_iff,mem_ofPred_eq,mem_compl_iff,
        Nat.cast_succ,ENat.natCast_add_one_le_iff,not_lt]
      exact ⟨fun h => ⟨h.ge,h.le⟩,fun h => le_antisymm h.2 h.1⟩
    rw [he]
    exact (measurable_ge G n).inter (measurable_ge G (n+1)).compl
  exact (measurable_of_countable ENat.toNat).comp hm

/-- Advancing the residual clock preserves all distinct events. Their
times are strictly later than the inserted first observation. -/
theorem card_insert {e : Event} (ht : e.1 ∈ Ioo (0:ℝ) 1) {E : Set Event} (hf : E.Finite)
    (hE : ∀ a ∈ E, a.1 ∈ Ioc (0:ℝ) 1) :
    (insert e (advance e.1 '' E)).ncard = E.ncard + 1 := by
  have hinj : Function.Injective (advance e.1) := by
    rintro ⟨t,i,x⟩ ⟨s,j,y⟩
    simp [advance,source,amount,(sub_pos.mpr ht.2).ne']
  have hn : e ∉ advance e.1 '' E := by
    rintro ⟨a,ha,he⟩
    have hl : e.1 < (advance e.1 a).1 :=
      lt_add_of_pos_right _ (mul_pos (sub_pos.mpr ht.2) (hE a ha).1)
    exact hl.ne (congrArg Prod.fst he).symm
  rw [ncard_insert_of_notMem hn (hf.image _),ncard_image_of_injective E hinj]

end Sharp.PS.Next
