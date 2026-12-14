module

public import ProphetSecretary.Proofs.Games.NextSplit
public import ProphetSecretary.Proofs.Games.SlotsDistinct

/-! For a finite active set there are finitely many possible first offers
in each draw. We sum over the batch indices and the active labels. Distinct
arrival times ensure that exactly one summand contributes on nonempty draws. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Next
open Game

variable {G : Game} {B : ℝ}

theorem measurable_empty (G : Game) : MeasurableSet {w | offers G w = ∅} := by
  have eq (w : Draw) : offers G w = ∅ ↔ G.active = ∅ ∧ w.2.1 = 0 := by
    simp only [offers,pointsOf,cloud,union_empty_iff,image_eq_empty]
    have hb : {i : ℕ | i < w.2.1} = ∅ ↔ w.2.1 = 0 := by
      constructor
      · intro h
        by_contra hn
        have h0 : 0 ∈ {i : ℕ | i < w.2.1} := Nat.pos_of_ne_zero hn
        rw [h] at h0
        contradiction
      · intro h
        simp [h]
    rw [hb]
  simp_rw [eq]
  exact (MeasurableSet.const _).inter (measurableSet_eq_fun measurable_snd.fst measurable_const)

private abbrev Index := ℕ ⊕ ℕ

private def indices (hf : G.active.Finite) (w : Draw) : Finset Index :=
  (Finset.range w.2.1).disjSum hf.toFinset

private def eventAt (w : Draw) : Index → Event
  | .inl j => point 0 (w.2.2 j)
  | .inr i => point (i+1) (w.1 i)

private lemma event_mem (hf : G.active.Finite) (w : Draw) (e : Event) :
    e ∈ offers G w ↔ ∃ i ∈ indices hf w, eventAt w i = e := by
  constructor
  · rintro (⟨i,hi,rfl⟩|⟨_,⟨j,hj,rfl⟩,rfl⟩)
    · exact ⟨.inr i,Finset.inr_mem_disjSum.mpr (hf.mem_toFinset.mpr hi),rfl⟩
    · exact ⟨.inl j,Finset.inl_mem_disjSum.mpr (Finset.mem_range.mpr hj),rfl⟩
  · rintro ⟨i,hi,rfl⟩
    cases i with
    | inr i => exact .inl ⟨i,hf.mem_toFinset.mp (Finset.inr_mem_disjSum.mp hi),rfl⟩
    | inl j =>
      exact .inr ⟨_,⟨j,Finset.mem_range.mp (Finset.inl_mem_disjSum.mp hi),rfl⟩,rfl⟩

private lemma event_injective {w : Draw} (h : Function.Injective w.2.2) :
    Function.Injective (eventAt w) := by
  rintro (i|i) (j|j) he <;> simp only [eventAt,point,Prod.mk.injEq] at he
  · exact congrArg Sum.inl (h (Prod.ext he.1 he.2.2))
  · exact False.elim ((Nat.succ_ne_zero _ ) he.2.1.symm)
  · exact False.elim ((Nat.succ_ne_zero _ ) he.2.1)
  · exact congrArg Sum.inr (Nat.succ.inj he.2.1)

private lemma measurable_index (hf : G.active.Finite) (i : Index) :
    MeasurableSet {w | i ∈ indices hf w} := by
  cases i with
  | inl j =>
    simp only [indices, Finset.inl_mem_disjSum, Finset.mem_range]
    exact measurableSet_lt measurable_const measurable_snd.fst
  | inr j =>
    simp only [indices, Finset.inr_mem_disjSum]
    exact MeasurableSet.const _

private lemma measurable_time (i : Index) : Measurable (fun w => (eventAt w i).1) := by
  cases i <;> simp only [eventAt,point] <;> fun_prop

/-- Transfer the no-tie event through the finite-rate coupling before
introducing the test, which need not be measurable. -/
private lemma unique_times (h : G.bounded B) (hf : G.active.Finite) (hν : G.ν univ < ⊤) :
    ∀ᵐ w ∂Next.law G, ∀ i j : Index, i ∈ indices hf w → j ∈ indices hf w →
      (eventAt w i).1 = (eventAt w j).1 → i = j := by
  obtain ⟨ρ,_,hl,hr,he⟩ := law_coupling h hν
  have := clocks_prob h
  have : IsFiniteMeasure G.ν := ⟨hν⟩
  have hb : ∀ᵐ w ∂Next.law G, Function.Injective w.2.2 :=
    measurePreserving_snd.quasiMeasurePreserving.ae (Cloud.batch_injective G.ν)
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  have hm := (measurable_index hf i).imp ((measurable_index hf j).imp
    ((measurableSet_eq_fun (measurable_time i) (measurable_time j)).imp
      (MeasurableSet.const (i = j))))
  rw [← hr.map_eq,ae_map_iff hr.measurable.aemeasurable hm]
  filter_upwards [he,hl.quasiMeasurePreserving.ae (times_distinct h),
    hr.quasiMeasurePreserving.ae hb] with z hz ht hi a b eq
  rw [hz] at ht
  exact event_injective hi (ht ((event_mem hf z.2 _).mpr ⟨i,a,rfl⟩)
    ((event_mem hf z.2 _).mpr ⟨j,b,rfl⟩) eq)

theorem terms_ae (h : G.bounded B) (hf : G.active.Finite) (hν : G.ν univ < ⊤) (f : Test) :
    ∀ᵐ w ∂Next.law G, f (offers G w) =
      (if offers G w = ∅ then f ∅ else 0) + streamTerm G f w +
        ∑ i ∈ hf.toFinset, labelTerm G f i w := by
  filter_upwards [unique_times h hf hν] with w hw
  have eq : streamTerm G f w + ∑ i ∈ hf.toFinset, labelTerm G f i w =
      ∑ i ∈ indices hf w, firstTerm f (offers G w) (eventAt w i) :=
    (Finset.sum_disjSum _ _ (fun i => firstTerm f (offers G w) (eventAt w i))).symm
  rw [add_assoc,eq]
  by_cases hn : (indices hf w).Nonempty
  · obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image _ (fun i => (eventAt w i).1) hn
    have mem (j : Index) (hj : j ∈ indices hf w) :=
      (event_mem hf w _).mpr ⟨j,hj,rfl⟩
    have he : offers G w ≠ ∅ := nonempty_iff_ne_empty.mp ⟨_,mem i hi⟩
    have first : ∀ a ∈ offers G w, (eventAt w i).1 ≤ a.1 := by
      intro a ha
      obtain ⟨j,hj,rfl⟩ := (event_mem hf w a).mp ha
      exact hmin j hj
    rw [ite_eq_right he,zero_add,Finset.sum_eq_single_of_mem i hi,firstTerm,ite_eq_left first]
    intro j hj ne
    rw [firstTerm,ite_eq_right]
    exact fun h => ne (hw j i hj hi (le_antisymm (h _ (mem i hi)) (hmin _ hj)))
  · have he : offers G w = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a ha
      obtain ⟨i,hi,-⟩ := (event_mem hf w a).mp ha
      exact hn ⟨i,hi⟩
    simp [he,Finset.not_nonempty_iff_eq_empty.mp hn]

end Sharp.PS.Next
