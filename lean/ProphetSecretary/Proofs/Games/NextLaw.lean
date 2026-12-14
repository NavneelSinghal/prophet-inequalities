module

public import ProphetSecretary.Proofs.Games.Next
public import ProphetSecretary.Proofs.Games.SlotsJoint

/-! The finite-rate change of sample space. We use a single Poisson batch
in the first-observation argument, while the game itself uses mark bands.
The coupling matches the event sets, so policies see the same history. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Next
open Game

variable {G : Game} {B : ℝ}

theorem law_prob (h : G.bounded B) (hν : G.ν univ < ⊤) :
    IsProbabilityMeasure (Next.law G) := by
  have := clocks_prob h
  have : IsFiniteMeasure G.ν := ⟨hν⟩
  unfold Next.law
  infer_instance

/-- A deterministic realization of the offers in the original sample type.
The single batch goes in slot zero and all later batches have count zero.
We use the map to evaluate policies. The coupling below relates the laws. -/
def encode (w : Draw) : Sample :=
  (w.1,fun k => if k = 0 then w.2 else (0,fun _ => (0,0)))

theorem measurable_encode : Measurable encode := by
  unfold encode
  refine measurable_fst.prodMk (Measurable.of_eval fun k => ?_)
  by_cases hk : k = 0
  · simpa only [hk,ite_true] using (measurable_snd : Measurable (Prod.snd : Draw → Batch))
  · simp only [ite_eq_right hk]
    exact measurable_const

theorem events_encode (G : Game) (w : Draw) : G.events (encode w) = offers G w := by
  have he : stream (encode w) = cloud w.2 := by
    ext z
    rw [stream,mem_iUnion]
    constructor
    · rintro ⟨k,hk⟩
      cases k with
      | zero => exact hk
      | succ k => simp [encode,cloud] at hk
    · exact fun hz => ⟨0,hz⟩
  rw [events,he]
  rfl

theorem measurable_match (G : Game) :
    MeasurableSet {w : Sample × Draw | G.events w.1 = offers G w.2} := by
  simp only [← events_encode,Set.Subset.antisymm_iff]
  exact (Slots.events_subset_measurable G measurable_fst
    (measurable_encode.comp measurable_snd)).inter
    (Slots.events_subset_measurable G (measurable_encode.comp measurable_snd) measurable_fst)

/-- Superpose the whole finite stream on the same labels with zero stream.
Discard that auxiliary empty stream when projecting onto the single draw. -/
theorem law_coupling (h : G.bounded B) (hν : G.ν univ < ⊤) :
    ∃ ρ : Measure (Sample × Draw), IsProbabilityMeasure ρ ∧
      MeasurePreserving Prod.fst ρ G.sample ∧ MeasurePreserving Prod.snd ρ (Next.law G) ∧
      ∀ᵐ w ∂ρ, G.events w.1 = offers G w.2 := by
  let L : Game := {G with ν := 0}
  have hL : L.bounded B := by
    refine ⟨h.1,h.2.1,h.2.2.1,by simp [L],by simp [L],?_⟩
    intro x hx
    apply lt_of_le_of_lt _ (h.2.2.2.2.2 x hx)
    simp only [intensity,L,zero_add,add_apply]
    exact le_add_left le_rfl
  have eq : L.addStream G.ν = G := by simp [L,addStream]
  have nn : ∀ᵐ x ∂G.ν, 0 ≤ x := h.2.2.2.1.mono fun _ hx => hx.1
  obtain ⟨μ,hμ,h₁,h₂,he⟩ := superpose hL hν nn (by rw [eq]; exact h)
  rw [eq] at h₁ he
  have := sample_prob hL
  have := clocks_prob hL
  have := batches_prob hL
  have : IsFiniteMeasure G.ν := ⟨hν⟩
  have ha : MeasurePreserving (Prod.fst : Sample → Labels) L.sample
      (Measure.infinitePi G.clocks) :=
    measurePreserving_fst (ν := Measure.infinitePi L.batches)
  let draw (z : Joint) : Draw := ((jointBase z).1.1,(jointBase z).2)
  have hd : MeasurePreserving draw μ (Next.law G) :=
    (ha.prod (MeasurePreserving.id (batchLaw G.ν))).comp h₂
  let pair := fun z => (jointAdded z,draw z)
  have hm : Measurable pair := h₁.measurable.prodMk hd.measurable
  refine ⟨μ.map pair,(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hμ,
    ⟨measurable_fst,?_⟩,⟨measurable_snd,?_⟩,?_⟩
  · rw [Measure.map_map measurable_fst hm]
    exact h₁.map_eq
  · rw [Measure.map_map measurable_snd hm]
    exact hd.map_eq
  · rw [ae_map_iff hm.aemeasurable (measurable_match G)]
    filter_upwards [he,(measurePreserving_fst.comp h₂).quasiMeasurePreserving.ae
      (Clocks.empty_stream hL rfl)] with z hz hz'
    change G.events (jointAdded z) = offers G (draw z)
    change stream (jointBase z).1 = ∅ at hz'
    rw [hz,events,hz',image_empty,union_empty]
    rfl

end Sharp.PS.Next
