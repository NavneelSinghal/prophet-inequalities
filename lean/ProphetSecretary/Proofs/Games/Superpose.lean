module

public import ProphetSecretary.Proofs.Games.Screen

/-! Superposing an independent finite Poisson sample. The equality here
is an equality of observable event sets, so both games may use the same
random seed. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter ProbabilityTheory
open scoped Classical ENNReal Sharp.Cloud

namespace Sharp.Game

open Sharp.PS.Slots

variable {G : Game} {ν : Law} {B : ℝ}

theorem cloud_ae [IsFiniteMeasure ν] {p : ℝ → Prop} (hp : ∀ᵐ x ∂ν, p x) :
    ∀ᵐ b ∂batchLaw ν, ∀ z ∈ cloud b, p z.2 := by
  by_cases hn : ν univ = 0
  · have hz : ν = 0 := Measure.measure_univ_eq_zero.mp hn
    subst ν
    filter_upwards [PS.Clocks.zero_count] with b hb
    simp [cloud,hb]
  have ha : ∀ᵐ x ∂normalize ν, p x := by
    rw [normalize,ite_eq_right hn]
    exact Measure.ae_smul_measure hp _
  have hx (i : ℕ) : ∀ᵐ b ∂batchLaw ν, p (b.2 i).2 :=
    (measurePreserving_snd.comp ((measurePreserving_eval_infinitePi
      (fun _ : ℕ => uniform.prod (normalize ν)) i).comp
      measurePreserving_snd)).quasiMeasurePreserving.ae ha
  filter_upwards [ae_all_iff.mpr hx] with b hb z hz
  obtain ⟨i,_,rfl⟩ := hz
  exact hb i

theorem stream_ae (h : G.bounded B) {p : ℝ → Prop} (hp : ∀ᵐ x ∂G.ν, p x) :
    ∀ᵐ ω ∂G.sample, ∀ z ∈ stream ω, p z.2 := by
  have ha (k : ℕ) : ∀ᵐ ω ∂G.sample, ∀ z ∈ cloud (ω.2 k), p z.2 := by
    have := band_finite h k
    exact (batch_marginal h k).quasiMeasurePreserving.ae (cloud_ae (ae_restrict_of_ae hp))
  filter_upwards [ae_all_iff.mpr ha] with ω hw z hz
  obtain ⟨k,hk⟩ := mem_iUnion.mp hz
  exact hw k z hk

abbrev Joint := (ℕ → ℝ × ℝ) × (ℕ → Batch) × (ℕ → Batch) × Batch
def jointAdded (z : Joint) : Sample := (z.1,z.2.1)
def jointBase (z : Joint) : Sample × Batch := ((z.1,z.2.2.1),z.2.2.2)
def pointsOf (b : Batch) : Set Event := (fun z => (z.1,0,z.2)) '' cloud b

theorem superpose (h : G.bounded B) (hf : ν univ < ⊤)
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) (hadd : (G.addStream ν).bounded B) :
    ∃ μ : Measure Joint, IsProbabilityMeasure μ ∧
      MeasurePreserving jointAdded μ (G.addStream ν).sample ∧
      MeasurePreserving jointBase μ (G.sample.prod (batchLaw ν)) ∧
      ∀ᵐ z ∂μ, (G.addStream ν).events (jointAdded z) =
        G.events (jointBase z).1 ∪ pointsOf (jointBase z).2 := by
  obtain ⟨ρ,hρ,ha,hb,he⟩ := superpose_arrays_of_bounded h hf hadd
  have : IsFiniteMeasure ν := ⟨hf⟩
  have := sample_prob h
  have := clocks_prob h
  have := batches_prob h
  have : IsProbabilityMeasure (ArrayLaw G) := by unfold ArrayLaw; infer_instance
  let L := Measure.infinitePi G.clocks
  have hl := MeasurePreserving.id L
  have hp : MeasurePreserving jointBase (L.prod ρ) (G.sample.prod (batchLaw ν)) :=
    ((measurePreserving_prodAssoc L (ArrayLaw G) (batchLaw ν)).symm _).comp (hl.prod hb)
  refine ⟨L.prod ρ, inferInstance, hl.prod ha,hp,?_⟩
  filter_upwards [(measurePreserving_snd (μ := L)).quasiMeasurePreserving.ae he,
    (measurePreserving_snd.comp hp).quasiMeasurePreserving.ae (cloud_ae hν)] with z hz hz'
  have hu : stream (jointAdded z) = stream (jointBase z).1 ∪ cloud (jointBase z).2 := by
    change (⋃ k, original z.2.1 k) = _
    change original z.2.1 = combined z.2.2 at hz
    rw [hz]
    ext p
    constructor
    · intro hm
      obtain ⟨k,hk|hk⟩ := mem_iUnion.mp hm
      · exact Or.inl (mem_iUnion.mpr ⟨k,hk⟩)
      · exact Or.inr hk.1
    · rintro (hm|hm)
      · obtain ⟨k,hk⟩ := mem_iUnion.mp hm
        exact mem_iUnion.mpr ⟨k,Or.inl hk⟩
      · have hb : p.2 ∈ ⋃ k, band k := by rw [band_cover]; exact hz' p hm
        obtain ⟨k,hk⟩ := mem_iUnion.mp hb
        exact mem_iUnion.mpr ⟨k,Or.inr ⟨hm,trivial,hk⟩⟩
  rw [events,hu,image_union,← union_assoc]
  rfl

end Sharp.Game
