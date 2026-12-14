module

public import ProphetSecretary.Proofs.Games.SlotsCouple
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real ProbabilityTheory Filter
open scoped ENNReal NNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Slots
open Cloud Game

def avoid (A : Set Point) := {b | Disjoint (cloud b) A}

theorem avoid_measurable {A : Set Point} (hA : MeasurableSet A) :
    MeasurableSet (avoid A) := by
  rw [avoid,measurableSet_setOfPred]
  apply measurable_from_prod_countable_right
  intro n
  rw [← measurableSet_setOfPred]
  have he : {w : Tape | Disjoint (cloud (n,w)) A} =
      (↑(Finset.range n) : Set ℕ).pi (fun _ => Aᶜ) := by
    ext w
    simp [cloud,disjoint_left,Set.mem_pi]
  rw [he]
  exact MeasurableSet.pi (Finset.range n).countable_toSet (fun _ _ => hA.compl)

theorem avoid_probability (ν : Law) [IsFiniteMeasure ν] {A : Set Point}
    (hA : MeasurableSet A) :
    batchLaw ν (avoid A) = ENNReal.ofReal (exp (-(uniform.prod ν).real A)) := by
  let ρ := uniform.prod (normalize ν)
  have he (n : ℕ) : Prod.mk n ⁻¹' avoid A =
      (↑(Finset.range n) : Set ℕ).pi (fun _ => Aᶜ) := by
    ext w
    simp [avoid,cloud,disjoint_left,Set.mem_pi]
  rw [batchLaw, Measure.prod_apply (avoid_measurable hA)]
  simp_rw [he,Measure.infinitePi_pi _ (fun _ _ => hA.compl), Finset.prod_const, Finset.card_range]
  rw [poisson_pgf _ (ρ Aᶜ) (measure_ne_top _ _),ENNReal.coe_toNNReal_eq_toReal]
  change ENNReal.ofReal (exp (-ν.real univ + ν.real univ * ρ.real Aᶜ)) = _
  rw [measureReal_compl hA,probReal_univ (μ:=ρ),point_factor ν]
  simp only [measureReal_def,smul_apply,smul_eq_mul,ENNReal.toReal_mul,ρ]
  congr 2
  ring

theorem avoid_add (μ ν : Law) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {A : Set Point}
    (hA : MeasurableSet A) :
    batchLaw (μ+ν) (avoid A) = batchLaw μ (avoid A) * batchLaw ν (avoid A) := by
  rw [avoid_probability _ hA,avoid_probability _ hA,avoid_probability _ hA,
    Measure.prod_add,measureReal_add_apply,neg_add,exp_add,ENNReal.ofReal_mul (exp_pos _).le]

def zone (k : ℕ) : Set Point := univ ×ˢ band k

theorem zone_measurable (k : ℕ) : MeasurableSet (zone k) :=
  MeasurableSet.univ.prod (band_measurable k)

def regions (A : ℕ → Set Point) := ⋃ k, A k ∩ zone k

theorem regions_measurable {A : ℕ → Set Point} (hA : ∀ i, MeasurableSet (A i)) :
    MeasurableSet (regions A) := .iUnion fun i => (hA i).inter (zone_measurable i)

theorem regions_measure (ν : Law) [IsFiniteMeasure ν] (A : ℕ → Set Point)
    (hA : ∀ i, MeasurableSet (A i)) :
    (∑' k, uniform.prod (ν.restrict (band k)) (A k)) = uniform.prod ν (regions A) := by
  have hd : Pairwise (Function.onFun Disjoint fun k => A k ∩ zone k) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hp hq => disjoint_left.mp (band_disjoint hij) hp.2.2 hq.2.2
  rw [regions,measure_iUnion hd (fun i => (hA i).inter (zone_measurable i))]
  refine tsum_congr fun k => ?_
  rw [← Measure.restrict_apply (hA k),zone,← Measure.prod_restrict,Measure.restrict_univ]

/-- Splitting a finite batch into the prescribed mark bands yields
independent void probabilities, including for infinitely many tests. -/
theorem avoid_regions (ν : Law) [IsFiniteMeasure ν] (A : ℕ → Set Point)
    (hA : ∀ i, MeasurableSet (A i)) :
    (∏' k, batchLaw (ν.restrict (band k)) (avoid (A k))) = batchLaw ν (avoid (regions A)) := by
  have he := regions_measure ν A hA
  have hs : HasSum (fun k => (uniform.prod (ν.restrict (band k))).real (A k))
      ((uniform.prod ν).real (regions A)) := by
    unfold Measure.real
    rw [← he, ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
    exact ENNReal.hasSum_toReal (he ▸ measure_ne_top (uniform.prod ν) _)
  simp_rw [avoid_probability _ (hA _),avoid_probability _ (regions_measurable hA)]
  have ht := ENNReal.tendsto_ofReal (hs.neg.exp)
  simp only [← exp_eq_exp_ℝ, Function.comp_apply] at ht
  simp_rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le)] at ht
  exact HasProd.tprod_eq ht

abbrev ArrayLaw (G : Game) := Measure.infinitePi G.batches
def original (w : ℕ → Batch) (k : ℕ) := cloud (w k)
def combined (z : (ℕ → Batch) × Batch) (k : ℕ) :=
  cloud (z.1 k) ∪ (cloud z.2 ∩ zone k)

theorem miss_original (A : ℕ → Set Point) :
    miss original A = univ.pi (fun k => avoid (A k)) := by
  ext w
  simp [miss,original,Set.mem_pi,avoid]

theorem miss_combined (A : ℕ → Set Point) :
    miss combined A = miss original A ×ˢ avoid (regions A) := by
  ext w
  simp only [miss,original,combined,avoid,mem_prod,mem_ofPred_eq,disjoint_union_left,
    regions,disjoint_iUnion_right,forall_and]
  exact and_congr_right fun _ => forall_congr' fun i => by
    rw [disjoint_iff_inter_eq_empty,disjoint_iff_inter_eq_empty,inter_assoc,inter_comm (zone i)]

theorem superpose_arrays_of_bounded {G : Game} {ν : Law} {B : ℝ} (h : G.bounded B)
    (hν : ν univ < ⊤) (hadd : (G.addStream ν).bounded B) :
    ∃ ρ : Measure ((ℕ → Batch) × (ℕ → Batch) × Batch), IsProbabilityMeasure ρ ∧
      MeasurePreserving Prod.fst ρ (ArrayLaw (G.addStream ν)) ∧
      MeasurePreserving Prod.snd ρ ((ArrayLaw G).prod (batchLaw ν)) ∧
      ∀ᵐ w ∂ρ, original w.1 = combined w.2 := by
  have : IsFiniteMeasure ν := ⟨hν⟩
  have := batches_prob h
  have := batches_prob hadd
  have := band_finite h
  have : StandardBorelSpace (ℕ → Batch) := StandardBorelSpace.pi_countable (α:=fun _ : ℕ => Batch)
  have : StandardBorelSpace ((ℕ → Batch) × Batch) := StandardBorelSpace.prod
  have hc (b : Batch) : (cloud b).Finite := (finite_Iio b.1).image b.2
  refine couple_bands original combined (fun _ _ => hc _)
    (fun _ _ => (hc _).union ((hc _).inter_of_left _)) ?_ ?_ ?_
  · exact fun k _ hA => measurable_pi_apply (X:=fun _ : ℕ => Batch) k (avoid_measurable hA)
  · intro k U hU
    have he : {z | Disjoint (combined z k) U} =
        {w : ℕ → Batch | Disjoint (cloud (w k)) U} ×ˢ avoid (U ∩ zone k) := by
      ext w
      simp only [mem_ofPred_eq,combined,mem_prod,avoid,disjoint_union_left]
      exact and_congr_right fun _ => by rw [disjoint_iff_inter_eq_empty,disjoint_iff_inter_eq_empty,inter_assoc,inter_comm (zone k)]
    rw [he]
    exact (measurable_pi_apply (X:=fun _ : ℕ => Batch) k (avoid_measurable hU)).prod
      (avoid_measurable (hU.inter (zone_measurable k)))
  · intro A hA
    rw [miss_combined,miss_original,Measure.prod_prod,
      Measure.infinitePi_pi_univ _ (fun k => avoid_measurable (hA k)),
      Measure.infinitePi_pi_univ _ (fun k => avoid_measurable (hA k)),
      ← avoid_regions ν A hA]
    simp only [batches,addStream,Measure.restrict_add,avoid_add _ _ (hA _)]
    exact tprod_mul_prob (fun _ => prob_le_one) (fun _ => prob_le_one)

theorem superpose_arrays {G : Game} {ν : Law} {B : ℝ} (h : G.bounded B)
    (hν : positiveMarks ν B) :
    ∃ ρ : Measure ((ℕ → Batch) × (ℕ → Batch) × Batch), IsProbabilityMeasure ρ ∧
      MeasurePreserving Prod.fst ρ (ArrayLaw (G.addStream ν)) ∧
      MeasurePreserving Prod.snd ρ ((ArrayLaw G).prod (batchLaw ν)) ∧
      ∀ᵐ w ∂ρ, original w.1 = combined w.2 :=
  superpose_arrays_of_bounded h hν.1 (bounded_addStream h hν)

end Sharp.PS.Slots
