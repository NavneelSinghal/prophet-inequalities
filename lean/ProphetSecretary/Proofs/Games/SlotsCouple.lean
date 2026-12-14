module

public import ProphetSecretary.Proofs.Games.SlotsTransfer
public import Mathlib.Probability.Kernel.CondDistrib

@[expose] public section
noncomputable section
open MeasureTheory Set Real ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Slots

/-- Two samplers with the same law of observable data can be run on one
space with identical observations. Condition the second sampler on the
first one's output. This kernel is for comparing laws, not online play. -/
theorem couple {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [StandardBorelSpace β] [Nonempty β] [MeasurableEq γ]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → γ} {g : β → γ} (hf : Measurable f) (hg : Measurable g)
    (he : μ.map f = ν.map g) :
    ∃ ρ : Measure (α × β), IsProbabilityMeasure ρ ∧ MeasurePreserving Prod.fst ρ μ ∧
      MeasurePreserving Prod.snd ρ ν ∧ ∀ᵐ w ∂ρ, f w.1 = g w.2 := by
  let κ := condDistrib id g ν
  let ρ := μ ⊗ₘ κ.comap f hf
  let h (z : α × β) := (f z.1,z.2)
  have hh : Measurable h := (hf.comp measurable_fst).prodMk measurable_snd
  have he' : ρ.map h = ν.map (fun b => (g b,b)) := by
    have hg' := compProd_map_condDistrib (μ:=ν) hg.aemeasurable measurable_id.aemeasurable
    change ν.map g ⊗ₘ κ = ν.map (fun b => (g b,b)) at hg'
    rw [← hg',← he]
    ext s hs
    rw [Measure.map_apply hh hs,Measure.compProd_apply (hh hs),Measure.compProd_apply hs,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
    rfl
  refine ⟨ρ,inferInstance,⟨measurable_fst,Measure.fst_compProd _ _⟩,⟨measurable_snd,?_⟩,?_⟩
  · have hs := congrArg (fun m => Measure.snd m) he'
    have hm : Measurable (fun b => (g b,b)) := hg.prodMk measurable_id
    simp only [Measure.snd,Measure.map_map measurable_snd hh,
      Measure.map_map measurable_snd hm] at hs
    exact hs.trans Measure.map_id
  · have hset : MeasurableSet {w : γ × β | w.1 = g w.2} :=
      measurableSet_eq_fun measurable_fst (hg.comp measurable_snd)
    apply (ae_map_iff hh.aemeasurable hset).mp
    rw [he']
    exact (ae_map_iff (hg.prodMk measurable_id).aemeasurable hset).mpr (.of_forall fun _ => rfl)

variable {ι : Type}

def test (s : Finset ι) := {w : ι → Prop | ∀ i ∈ s, w i}

theorem measurable_test [Countable ι] (s : Finset ι) : MeasurableSet (test s) := by
  rw [test, measurableSet_setOfPred]
  exact Measurable.forall fun i => Measurable.forall fun _ => measurable_pi_apply i

theorem ext_tests [Countable ι] {μ ν : Measure (ι → Prop)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (he : ∀ s : Finset ι, μ (test s) = ν (test s)) : μ = ν := by
  refine ext_of_generate_finite (range (test (ι:=ι))) ?_ ?_ ?_ (by simp)
  · apply le_antisymm
    · apply iSup_le
      intro i
      let : MeasurableSpace (ι → Prop) := MeasurableSpace.generateFrom (range test)
      rw [← measurable_iff_comap_le,← measurableSet_setOfPred]
      apply MeasurableSpace.measurableSet_generateFrom
      exact ⟨{i},by ext w; simp [test]⟩
    · exact MeasurableSpace.generateFrom_le (by rintro _ ⟨s,rfl⟩; exact measurable_test s)
  · rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ _
    refine ⟨s ∪ t,?_⟩
    ext w
    simp [test,or_imp,forall_and]
  · rintro _ ⟨s,rfl⟩
    exact he s

open Cloud
abbrev BasicOpen := ↥(countableBasis Point)
abbrev Code := ℕ × BasicOpen → Prop

def code (C : ℕ → Set Point) : Code := fun i => Disjoint (C i.1) i.2.val

theorem code_inj {C D : ℕ → Set Point} (hC : ∀ i, (C i).Finite) (hD : ∀ i, (D i).Finite)
    (he : code C = code D) : C = D := by
  have sub (A B : ℕ → Set Point) (hb : ∀ i, (B i).Finite) (ha : code A = code B) (k : ℕ) :
      A k ⊆ B k := by
    intro p hp
    by_contra hn
    obtain ⟨U,hu,hp',hU⟩ := (isBasis_countableBasis Point).mem_nhds_iff.mp
      ((hb k).isClosed.isOpen_compl.mem_nhds hn)
    have hdis : code B (k,⟨U,hu⟩) := disjoint_left.mpr (fun _ hx hy => hU hy hx)
    rw [← ha] at hdis
    exact disjoint_left.mp hdis hp hp'
  exact funext fun k => Set.Subset.antisymm (sub _ _ hD he k) (sub _ _ hC he.symm k)

def miss {α : Type} (C : α → ℕ → Set Point) (A : ℕ → Set Point) :=
  {w | ∀ k, Disjoint (C w k) (A k)}

/-- Equality of the probabilities of no points in measurable regions
determines all the finite bands jointly, not merely their separate laws. -/
theorem couple_bands {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] [Nonempty β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (C : α → ℕ → Set Point) (D : β → ℕ → Set Point)
    (hC : ∀ w k, (C w k).Finite) (hD : ∀ w k, (D w k).Finite)
    (mC : ∀ k U, MeasurableSet U → MeasurableSet {w | Disjoint (C w k) U})
    (mD : ∀ k U, MeasurableSet U → MeasurableSet {w | Disjoint (D w k) U})
    (he : ∀ A : ℕ → Set Point, (∀ k, MeasurableSet (A k)) → μ (miss C A) = ν (miss D A)) :
    ∃ ρ : Measure (α × β), IsProbabilityMeasure ρ ∧ MeasurePreserving Prod.fst ρ μ ∧
      MeasurePreserving Prod.snd ρ ν ∧ ∀ᵐ w ∂ρ, C w.1 = D w.2 := by
  have : Countable BasicOpen := (countable_countableBasis Point).to_subtype
  have hm {Ω : Type} [MeasurableSpace Ω] (F : Ω → ℕ → Set Point)
      (h : ∀ k U, MeasurableSet U → MeasurableSet {w | Disjoint (F w k) U}) :
      Measurable (code ∘ F) := by
    refine Measurable.of_eval fun i => measurableSet_setOfPred.mp ?_
    exact h i.1 _ ((isBasis_countableBasis _).isOpen i.2.property).measurableSet
  have hmap : μ.map (code ∘ C) = ν.map (code ∘ D) := by
    have := (Measure.isProbabilityMeasure_map_iff (hm C mC).aemeasurable).mpr
      (inferInstance : IsProbabilityMeasure μ)
    have := (Measure.isProbabilityMeasure_map_iff (hm D mD).aemeasurable).mpr
      (inferInstance : IsProbabilityMeasure ν)
    apply ext_tests
    intro s
    let A (k : ℕ) := ⋃ i ∈ s, if i.1 = k then i.2.val else ∅
    have hA (k : ℕ) : MeasurableSet (A k) := by
      refine .biUnion s.countable_toSet fun i _ => ?_
      split_ifs
      · exact ((isBasis_countableBasis _).isOpen i.2.property).measurableSet
      · exact .empty
    have hp {Ω : Type} (F : Ω → ℕ → Set Point) : (code ∘ F) ⁻¹' test s = miss F A := by
      ext w
      constructor
      · intro hw k
        refine disjoint_left.mpr fun p hp ha => ?_
        obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp ha
        split_ifs at hu with hik
        · subst k
          exact disjoint_left.mp (hw i hi) hp hu
        · exact hu
      · intro hw i hi
        exact (hw i.1).mono_right (fun p hp => mem_iUnion₂.mpr
          ⟨i,hi,by simpa using hp⟩)
    rw [Measure.map_apply (hm C mC) (measurable_test s),
      Measure.map_apply (hm D mD) (measurable_test s),hp,hp,he A hA]
  obtain ⟨ρ,hρ,hf,hg,h⟩ := couple (hm C mC) (hm D mD) hmap
  exact ⟨ρ,hρ,hf,hg,h.mono fun w hw => code_inj (hC _) (hD _) hw⟩

end Sharp.PS.Slots
