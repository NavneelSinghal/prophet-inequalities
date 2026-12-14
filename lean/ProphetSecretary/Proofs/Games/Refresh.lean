module

public import ProphetSecretary.Proofs.Games.SlotsDistinct
public import ProphetSecretary.Proofs.Games.SlotsSingle

/-! A fresh independent clock and mark can be used to replace one label.
The identity is proved first on cylinder sets as for a homogeneous tape
in IID.Batch. Here every coordinate may have a different law. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real ProbabilityTheory Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Game
variable {G : Game} {B : ℝ}

theorem update_family {α : Type} [MeasurableSpace α] (ρ : ℕ → Measure α)
    [∀ j, IsProbabilityMeasure (ρ j)] (i : ℕ) :
    MeasurePreserving (fun z : (ℕ → α) × α => Function.update z.1 i z.2)
      ((Measure.infinitePi ρ).prod (ρ i)) (Measure.infinitePi ρ) := by
  let f := fun z : (ℕ → α) × α => Function.update z.1 i z.2
  have hf : Measurable f := by
    refine Measurable.of_eval fun j => ?_
    by_cases h : j = i
    · subst j; simpa [f] using (measurable_snd (α:=ℕ → α) (β:=α))
    · simp only [f, Function.update_of_ne h]
      fun_prop
  refine ⟨hf, Measure.eq_infinitePi _ ?_⟩
  intro s t ht
  rw [Measure.map_apply hf (.pi s.countable_toSet fun j _ => ht j)]
  by_cases h : i ∈ s
  · have he : f ⁻¹' ((s : Set ℕ).pi t) =
        (((s.erase i : Finset ℕ) : Set ℕ).pi t) ×ˢ t i := by
      ext z
      simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_erase, mem_prod, f]
      constructor
      · intro hh
        constructor
        · rintro j ⟨hj,hjs⟩
          simpa [hj] using hh j hjs
        · simpa using hh i h
      · rintro ⟨hh,hz⟩ j hj
        by_cases hji : j = i
        · subst j; simpa using hz
        · simpa [hji] using hh j ⟨hji,hj⟩
    rw [he, Measure.prod_prod, Measure.infinitePi_pi _ (fun j _ => ht j),
      Finset.prod_erase_mul _ _ h]
  · have he : f ⁻¹' ((s : Set ℕ).pi t) = ((s : Set ℕ).pi t) ×ˢ univ := by
      ext z
      simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, mem_univ, and_true, f]
      exact forall_congr' fun j => forall_congr' fun hj => by
        rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact h hj)]
    rw [he, Measure.prod_prod, Measure.infinitePi_pi _ (fun j _ => ht j), measure_univ, mul_one]

def refresh (i : ℕ) (p : ℝ × ℝ) (w : Sample) : Sample := (Function.update w.1 i p,w.2)

theorem refresh_map (h : G.bounded B) (i : ℕ) :
    MeasurePreserving (fun z => refresh i z.1 z.2)
      ((G.clocks i).prod G.sample) G.sample := by
  have := clocks_prob h
  have := batches_prob h
  let C := Measure.infinitePi G.clocks
  let A := Measure.infinitePi G.batches
  have h1 := (measurePreserving_prodAssoc (G.clocks i) C A).symm _
  have h2 := (update_family G.clocks i).comp (PS.Slots.swap_mp (G.clocks i) C)
  exact (h2.prod (MeasurePreserving.id A)).comp h1

end Sharp.Game
