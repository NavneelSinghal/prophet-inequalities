module

public import ProphetSecretary.Proofs.Games.ThinBatch

/-! Independent thinning in every mark band, ps/at.tex lines 581–586.
The coupling uses the same clocks and marks for all labels in both games. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Sharp.Cloud

namespace Sharp.PS.Thin
open Game

abbrev Tape := ℕ → ℕ → ℝ
def tape : Measure Tape := Measure.infinitePi (fun _ : ℕ => coins)

theorem tape_prob : IsProbabilityMeasure tape := by
  have := coins_prob
  unfold tape
  infer_instance

def thinned (p : ℝ) (G : Game) (w : Sample) (q : Tape) :=
  (fun i => ((w.1 i).1,i+1,(w.1 i).2)) '' G.active ∪
  (fun a : ℝ × ℝ => (a.1,0,a.2)) '' (⋃ k, kept p (w.2 k,q k))

variable {H G : Game} {B p : ℝ}

private def pair (z : (ℕ → Batch) × Tape) (k : ℕ) := (z.1 k,z.2 k)

/-- The batch and coin sequence at each band are independent, and these
pairs are independent across bands. Check the law on finite projections. -/
private theorem pair_preserves (h : G.bounded B) :
    MeasurePreserving pair ((Slots.ArrayLaw G).prod tape)
      (Measure.infinitePi fun k => (G.batches k).prod coins) := by
  have := coins_prob
  have := tape_prob
  have := batches_prob h
  have hf : Measurable pair := by unfold pair; fun_prop
  refine ⟨hf,((Measure.isProjectiveLimit_infinitePi _).unique ?_).symm⟩
  intro s
  have hb : MeasurePreserving s.restrict (Slots.ArrayLaw G) (Measure.pi fun i : s => G.batches i) :=
    ⟨by fun_prop, Measure.infinitePi_map_restrict _⟩
  have hc : MeasurePreserving s.restrict tape (Measure.pi fun _ : s => coins) :=
    ⟨by fun_prop, Measure.infinitePi_map_restrict _⟩
  have hq := (measurePreserving_arrowProdEquivProdArrow Batch (ℕ → ℝ) s
    (fun i => G.batches i) (fun _ => coins)).symm _
  rw [Measure.map_map (by fun_prop :
    Measurable (s.restrict (π := fun _ => Batch × (ℕ → ℝ)))) hf]
  exact (hq.comp (hb.prod hc)).map_eq

private def bands (p : ℝ) (z : (ℕ → Batch) × Tape) (k : ℕ) := kept p (pair z k)

private theorem couple_arrays (h : G.bounded B) (hH : H.bounded B)
    (hp : p ∈ Icc 0 1) (hν : H.ν = ENNReal.ofReal p • G.ν) :
    ∃ ρ : Measure ((ℕ → Batch) × (ℕ → Batch) × Tape), IsProbabilityMeasure ρ ∧
      MeasurePreserving Prod.fst ρ (Slots.ArrayLaw H) ∧
      MeasurePreserving Prod.snd ρ ((Slots.ArrayLaw G).prod tape) ∧
      ∀ᵐ w ∂ρ, Slots.original w.1 = bands p w.2 := by
  have := coins_prob
  have := tape_prob
  have := batches_prob h
  have := batches_prob hH
  have : StandardBorelSpace (ℕ → Batch) :=
    StandardBorelSpace.pi_countable (α:=fun _ : ℕ => Batch)
  have : StandardBorelSpace Tape :=
    StandardBorelSpace.pi_countable (α:=fun _ : ℕ => ℕ → ℝ)
  have : StandardBorelSpace ((ℕ → Batch) × Tape) := StandardBorelSpace.prod
  refine Slots.couple_bands Slots.original (bands p) ?_ ?_ ?_ ?_ ?_
  · exact fun w k => (finite_Iio (w k).1).image (w k).2
  · intro w k
    change ((w.1 k).2 '' {i | i < (w.1 k).1 ∧ w.2 k i ≤ p}).Finite
    apply Set.Finite.image
    exact (finite_Iio (w.1 k).1).subset (fun _ hx => hx.1)
  · exact fun k _ hA => measurable_pi_apply (X:=fun _ : ℕ => Batch) k
      (Slots.avoid_measurable hA)
  · intro k U hU
    have hm : Measurable (fun z => pair z k) := by unfold pair; fun_prop
    exact hm (avoid_measurable p hU)
  · intro A hA
    let T := fun k => {z | Disjoint (kept p z) (A k)}
    have ht (k : ℕ) : MeasurableSet (T k) := avoid_measurable p (hA k)
    have he : Slots.miss (bands p) A = pair ⁻¹' (univ.pi T) := by
      ext z
      simp [Slots.miss,Set.mem_pi,bands,T]
    rw [Slots.miss_original,he,
      (pair_preserves h).measure_preimage (MeasurableSet.univ_pi ht).nullMeasurableSet,
      Measure.infinitePi_pi_univ _ (fun k => Slots.avoid_measurable (hA k)),
      Measure.infinitePi_pi_univ _ ht]
    refine tprod_congr fun k => ?_
    have := band_finite h k
    rw [batches,hν,Measure.restrict_smul]
    exact (avoid_probability _ hp (hA k)).symm

/-- Add one common sequence of label clocks and marks to the coupled
stream arrays. Both samples have the specified event sets almost surely. -/
theorem coupling (h : G.bounded B) (hH : H.bounded B) (ha : H.active = G.active)
    (hl : H.law = G.law) (hp : p ∈ Icc 0 1) (hν : H.ν = ENNReal.ofReal p • G.ν) :
    ∃ ρ : Measure (Sample × Sample × Tape), IsProbabilityMeasure ρ ∧
      MeasurePreserving Prod.fst ρ H.sample ∧ MeasurePreserving Prod.snd ρ (G.sample.prod tape) ∧
      ∀ᵐ w ∂ρ, H.events w.1 = thinned p G w.2.1 w.2.2 := by
  obtain ⟨ρ,hρ,h₁,h₂,he⟩ := couple_arrays h hH hp hν
  have := clocks_prob h
  have := batches_prob h
  have := batches_prob hH
  have := tape_prob
  let L := Measure.infinitePi G.clocks
  let f := fun z : (ℕ → ℝ × ℝ) × (ℕ → Batch) × (ℕ → Batch) × Tape =>
    ((z.1,z.2.1),(z.1,z.2.2.1),z.2.2.2)
  have hf : Measurable f := by unfold f; fun_prop
  have hcl : H.clocks = G.clocks := by funext i; simp [clocks,ha,hl]
  have hleft : MeasurePreserving (Prod.fst ∘ f) (L.prod ρ) H.sample := by
    change MeasurePreserving _ _ ((Measure.infinitePi H.clocks).prod (Slots.ArrayLaw H))
    rw [hcl]
    exact (MeasurePreserving.id L).prod h₁
  have hright : MeasurePreserving (Prod.snd ∘ f) (L.prod ρ) (G.sample.prod tape) :=
    ((measurePreserving_prodAssoc L (Slots.ArrayLaw G) tape).symm _).comp
      ((MeasurePreserving.id L).prod h₂)
  refine ⟨(L.prod ρ).map f, (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr
    inferInstance,⟨measurable_fst,?_⟩,⟨measurable_snd,?_⟩,?_⟩
  · rw [Measure.map_map measurable_fst hf,hleft.map_eq]
  · rw [Measure.map_map measurable_snd hf,hright.map_eq]
  · let g := fun z : Sample × Sample × Tape => (z.1.1,z.1.2,z.2.1.2,z.2.2)
    have hr : range f = {z | z.1.1 = z.2.1.1} := by
      ext z
      constructor
      · rintro ⟨w,rfl⟩
        rfl
      · intro hz
        exact ⟨g z, Prod.ext rfl (Prod.ext (Prod.ext hz rfl) rfl)⟩
    have hm : MeasurableSet (range f) := by
      rw [hr]
      exact measurableSet_eq_fun measurable_fst.fst measurable_snd.fst.fst
    have hemb := MeasurableEmbedding.of_measurable_inverse hf hm
      (show Measurable g by unfold g; fun_prop) (fun _ => rfl)
    rw [hemb.ae_map_iff]
    filter_upwards [(measurePreserving_snd (μ := L)).quasiMeasurePreserving.ae he] with z hz
    change Slots.original z.2.1 = bands p z.2.2 at hz
    have hu := congrArg (fun C : ℕ → Set (ℝ × ℝ) => ⋃ k, C k) hz
    unfold events thinned
    rw [ha,show stream (f z).1 = (⋃ k, kept p ((f z).2.1.2 k,(f z).2.2 k)) from hu]

end Sharp.PS.Thin
