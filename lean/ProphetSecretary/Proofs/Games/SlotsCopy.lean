module

public import ProphetSecretary.Proofs.Games.SlotsComparison

@[expose] public section
noncomputable section
open MeasureTheory Set Real ProbabilityTheory Filter
open scoped ENNReal NNReal Classical Topology Sharp.Cloud
namespace Sharp

namespace Game

/-- Decisions remain measurable after changing the sampler and choosing a
new measurable candidate. Search through the countably many actual events
to avoid making any assumption about a measurable space on event sets. -/
theorem measurable_candidates_comp {H : Game} {r : Policy} (hr : H.Legal r)
    {Ω : Type} [MeasurableSpace Ω] {z : Ω → ℝ × Sample} (hz : Measurable z)
    {e : Ω → Event} (he : Measurable e) :
    MeasurableSet {ω | e ω ∈ H.candidates r (z ω)} := by
  have heq (ω : Ω) : e ω ∈ H.candidates r (z ω) ↔
      ∃ i, readEvent (z ω).2 i = e ω ∧ readEvent (z ω).2 i ∈ H.candidates r (z ω) := by
    constructor
    · intro h
      obtain ⟨i,_,hi⟩ := mem_events.mp h.1
      exact ⟨i,hi,hi.symm ▸ h⟩
    · rintro ⟨i,h,hi⟩
      exact h ▸ hi
  simp_rw [heq]
  rw [measurableSet_setOfPred]
  exact Measurable.exists fun i =>
    (measurableSet_setOfPred.mp (measurableSet_eq_fun
      ((measurable_readEvent i).comp hz.snd) he)).and
    (measurableSet_setOfPred.mp (hz (hr.2.1 _ (measurable_readEvent i))))

end Game

namespace PS.Slots
open Game

/-- ps/at.tex:89–103. Slot failures are discarded. Successful slots and
the existing stream are both read as source zero. -/
def keep (N : ℕ) (e : Event) : Prop :=
  source e = 0 ∨ N < source e ∨ 0 < amount e

def project (N : ℕ) (e : Event) : Event := (e.1,source e - N,amount e)
def projectSet (N : ℕ) (E : Set Event) := project N '' {e ∈ E | keep N e}
def copy (N : ℕ) (r : Policy) : Policy :=
  fun u E e => keep N e ∧ r u (projectSet N E) (project N e)

theorem measurable_project (N : ℕ) : Measurable (project N) := by
  unfold project source amount
  fun_prop

theorem measurable_keep (N : ℕ) : MeasurableSet {e | keep N e} := by
  unfold keep source amount
  exact (measurable_snd.fst (measurableSet_singleton 0)).union
    ((measurable_snd.fst measurableSet_Ioi).union (measurable_snd.snd measurableSet_Ioi))

theorem mem_copy (N : ℕ) (r : Policy) (u : ℝ) (E : Set Event) (e : Event) :
    e ∈ eligible (copy N r) u E ↔ e ∈ E ∧ keep N e ∧
      project N e ∈ eligible r u (projectSet N E) := by
  have he : projectSet N {b ∈ E | b.1 < e.1} =
      {b ∈ projectSet N E | b.1 < (project N e).1} := by
    ext b
    constructor
    · rintro ⟨a,⟨⟨ha,ht⟩,hk⟩,rfl⟩
      exact ⟨⟨a,⟨ha,hk⟩,rfl⟩,ht⟩
    · rintro ⟨⟨a,⟨ha,hk⟩,rfl⟩,ht⟩
      exact ⟨a,⟨⟨ha,ht⟩,hk⟩,rfl⟩
  simp only [eligible,copy,mem_ofPred_eq,he]
  exact ⟨fun h => ⟨h.1,h.2.1,⟨e,⟨h.1,h.2.1⟩,rfl⟩,h.2.2⟩,fun h => ⟨h.1,h.2.1,h.2.2.2⟩⟩

/-- To check the decisions of a stream rule, an arbitrary array realizing
the projected event set suffices. Store one extra batch per slot here.
These are private indices, never passed to the rule. -/
def single (p : ℝ × ℝ) : Batch := (if 0 < p.2 then 1 else 0, fun _ => p)

def projectSample (N : ℕ) (ω : Sample) : Sample :=
  (fun i => ω.1 (N+i), fun k => if k < N then single (ω.1 k) else ω.2 (k-N))

theorem measurable_projectSample (N : ℕ) : Measurable (projectSample N) := by
  have hm : Measurable single := by
    exact (Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      measurable_const measurable_const).prodMk (Measurable.of_eval fun _ => measurable_id)
  unfold projectSample
  refine Measurable.prodMk (by fun_prop) (Measurable.of_eval fun i => ?_)
  split_ifs
  · exact hm.comp ((measurable_pi_apply i).comp measurable_fst)
  · fun_prop

theorem mem_cloud_single (p q : ℝ × ℝ) : q ∈ cloud (single p) ↔ 0 < p.2 ∧ p = q := by
  by_cases hp : 0 < p.2
  · simp [cloud,single,hp,eq_comm]
  · simp [cloud,single,hp]

theorem project_events (G : Game) (ν μ : Law) (m N : ℕ) (ω : Sample) :
    projectSet N ((G.slots m N ν).events ω) =
      (G.addStream μ).events (projectSample N ω) := by
  ext e
  constructor
  · rintro ⟨e,⟨(⟨i,hi,rfl⟩|⟨p,hp,rfl⟩),hk⟩,rfl⟩
    · rcases hi with hi|⟨j,hj,rfl⟩
      · change i < N at hi
        change i+1 = 0 ∨ N < i+1 ∨ 0 < (ω.1 i).2 at hk
        have hpos : 0 < (ω.1 i).2 := (hk.resolve_left (by omega)).resolve_left (by omega)
        right
        refine ⟨ω.1 i,mem_iUnion.mpr ⟨i,?_⟩,?_⟩
        · simp only [projectSample,ite_eq_left hi,mem_cloud_single,hpos,and_self]
        · simp [project,source,amount,Nat.sub_eq_zero_of_le hi]
      · left
        refine ⟨j,hj,?_⟩
        simp [project,source,amount,projectSample, Nat.add_assoc]
    · obtain ⟨k,hk⟩ := mem_iUnion.mp hp
      right
      refine ⟨p,mem_iUnion.mpr ⟨N+k,?_⟩,?_⟩
      · simpa [projectSample] using hk
      · simp [project,source,amount]
  · rintro (⟨j,hj,rfl⟩|⟨p,hp,rfl⟩)
    · refine ⟨_,⟨Or.inl ⟨N+j, (G.slots_active ν m N j).mpr hj,rfl⟩,Or.inr (Or.inl ?_)⟩,?_⟩
      · change N < N+j+1
        omega
      · simp [project,source,amount,projectSample,Nat.add_assoc]
    · obtain ⟨k,hk⟩ := mem_iUnion.mp hp
      by_cases hi : k < N
      · simp only [projectSample,ite_eq_left hi,mem_cloud_single] at hk
        rcases hk with ⟨hpos,rfl⟩
        refine ⟨_,⟨Or.inl ⟨k,Or.inl hi,rfl⟩,Or.inr (Or.inr hpos)⟩,?_⟩
        simp [project,source,amount,Nat.sub_eq_zero_of_le hi]
      · simp only [projectSample,ite_eq_right hi] at hk
        refine ⟨_,⟨Or.inr ⟨p,mem_iUnion.mpr ⟨k-N,hk⟩,rfl⟩,Or.inl rfl⟩,?_⟩
        simp [project,source,amount]

theorem copy_legal {G : Game} {μ : Law} {r : Policy} (hr : (G.addStream μ).Legal r)
    (ν : Law) (m N : ℕ) :
    (G.slots m N ν).Legal (copy N (earliest r)) := by
  let L := G.slots m N ν
  refine legal_of_decisions ?_ (.of_forall fun z hn => ?_)
  · intro e he
    simp only [candidates,mem_copy,project_events G ν μ]
    simp only [ofPred_and]
    refine MeasurableSet.inter (measurable_snd (L.measurable_event he)) ?_
    refine MeasurableSet.inter ((he.comp measurable_snd) (measurable_keep N)) ?_
    exact measurable_candidates_comp (legal_earliest (G:=G.addStream μ) (H:=G.addStream μ) rfl hr)
      (measurable_id.prodMap (measurable_projectSample N))
      ((measurable_project N).comp (he.comp measurable_snd))
  · obtain ⟨e,he⟩ := hn
    refine ⟨e,he,fun b hb => ?_⟩
    have hu := (mem_earliest _ _ _ _).mp ((mem_copy _ _ _ _ _).mp he).2.2
    have hv := (mem_earliest _ _ _ _).mp ((mem_copy _ _ _ _ _).mp hb).2.2
    exact hu.2 (project N b) hv.1

end PS.Slots
end Sharp
