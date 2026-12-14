module

public import ProphetSecretary.Proofs.Games.SlotsCopy
public import ProphetSecretary.Proofs.Games.SlotsDistinct

@[expose] public section
noncomputable section
open MeasureTheory Set Real ProbabilityTheory Filter
open scoped ENNReal NNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Slots
open Game

theorem first_eq_of_inj {E : Set Event} (hi : E.InjOn Prod.fst) {e : Event}
    (he : firstIn E e) : first E = e := by
  have hu : ∃! b, firstIn E b :=
    ⟨e,he,fun b hb => hi hb.1 he.1 (le_antisymm (hb.2 _ he.1) (he.2 _ hb.1))⟩
  rw [first,dite_eq_left hu]
  exact hu.unique hu.exists.choose_spec he

theorem project_times {E : Set Event} (N : ℕ) (hi : E.InjOn Prod.fst) :
    (projectSet N E).InjOn Prod.fst := by
  rintro _ ⟨e,⟨he,_⟩,rfl⟩ _ ⟨b,⟨hb,_⟩,rfl⟩ h
  exact congrArg (project N) (hi he hb h)

theorem project_first (N : ℕ) (r : Policy) (u : ℝ) (E : Set Event)
    (hi : E.InjOn Prod.fst) :
    project N (first (eligible (copy N (earliest r)) u E)) =
      first (eligible r u (projectSet N E)) := by
  let T := eligible r u (projectSet N E)
  let A := eligible (copy N (earliest r)) u E
  have ha (e : Event) : e ∈ A ↔ e ∈ E ∧ keep N e ∧ firstIn T (project N e) := by
    rw [show A = _ from rfl,mem_copy,mem_earliest]
  by_cases ht : ∃ t, firstIn T t
  · obtain ⟨t,ht⟩ := ht
    obtain ⟨e,⟨he,hk⟩,rfl⟩ := ht.1.1
    have hu : firstIn A e :=
      ⟨(ha _).mpr ⟨he,hk,ht⟩,fun b hb => ht.2 (project N b) ((ha _).mp hb).2.2.1⟩
    have hA : A.InjOn Prod.fst := hi.mono (fun _ h => h.1)
    have hT : T.InjOn Prod.fst := (project_times N hi).mono (fun _ h => h.1)
    exact (congrArg (project N) (first_eq_of_inj hA hu)).trans (first_eq_of_inj hT ht).symm
  · have hn : ¬∃! t, firstIn T t := fun h => ht h.exists
    have hm : ¬∃! a, firstIn A a := by
      rintro ⟨a,h,_⟩
      exact ht ⟨_,((ha a).mp h.1).2.2⟩
    change project N (first A) = first T
    rw [first,dite_eq_right hm,first,dite_eq_right hn]
    simp [project,expiry,amount,source]

/-- The probability statement needed in the first simulation. Slot failures
are ignored. The event sets then agree unless a slot has multiple marks. -/
def projection_coupling (S L : Game) (N : ℕ) (p : ℝ) : Prop :=
  ∃ μ : Measure (Sample × Sample), IsProbabilityMeasure μ ∧
    MeasurePreserving Prod.fst μ S.sample ∧ MeasurePreserving Prod.snd μ L.sample ∧
    ∃ D : Set (Sample × Sample), MeasurableSet D ∧ μ.real D ≤ p ∧
      ∀ᵐ w ∂μ, w ∉ D → S.events w.1 = projectSet N (L.events w.2)

/-- Deterministic part of the transfer from streams to slots. Neither the
rule nor its legality proof needs access to a coupling or hidden slot counts. -/
theorem stream_to_slots {G : Game} {ν σ : Law} {B K p : ℝ} {m N : ℕ}
    (hS : (G.addStream σ).bounded B) (hL : (G.slots m N ν).bounded B)
    (hb : G.bonus = 0) (hK : B + G.J ≤ K)
    (hc : projection_coupling (G.addStream σ) (G.slots m N ν) N p) :
    compare (G.addStream σ) (G.slots m N ν) K p := by
  intro r hr
  let S := G.addStream σ
  let L := G.slots m N ν
  obtain ⟨μ,hμ,hf,hg,D,hD,hp,he⟩ := hc
  have hu : MeasurePreserving id uniform uniform := ⟨measurable_id,Measure.map_id⟩
  have hm : MeasurableSet (Prod.snd ⁻¹' D : Set (ℝ × Sample × Sample)) := measurable_snd hD
  have hs : MeasurePreserving Prod.snd (uniform.prod μ) μ := measurePreserving_snd
  refine policy_coupling hS hL hb hb hK hr (copy_legal hr ν m N)
    (hu.prod hf) (hu.prod hg) hm ?_ ?_
  · rw [measureReal_def, hs.measure_preimage hD.nullMeasurableSet]
    exact hp
  · filter_upwards [hs.quasiMeasurePreserving.ae he,
      (hg.comp hs).quasiMeasurePreserving.ae (times_distinct hL)] with z hz ht hd
    have hplay : S.play r (z.1,z.2.1) =
        project N (L.play (copy N (earliest r)) (z.1,z.2.2)) := by
      change first (eligible r z.1 (S.events z.2.1)) = _
      rw [hz hd]
      exact (project_first _ _ _ _ ht).symm
    change S.score (S.play r (z.1,z.2.1)) ≤
      L.score (L.play (copy N (earliest r)) (z.1,z.2.2))
    rw [hplay]
    simp [score,S,L,slots,addStream,project,amount,elapsed,hb]

end Sharp.PS.Slots
