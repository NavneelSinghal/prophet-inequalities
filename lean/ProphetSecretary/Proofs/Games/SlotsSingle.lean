module

public import ProphetSecretary.Proofs.Games.SlotsSuperpose

@[expose] public section
noncomputable section
open MeasureTheory Set Real ProbabilityTheory Filter
open scoped ENNReal NNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Slots
open Cloud Game

theorem swap_mp {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving Prod.swap (μ.prod ν) (ν.prod μ) :=
  ⟨measurable_swap,Measure.prod_swap⟩

theorem split_mp {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (ρ : Measure γ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun z : α × β × γ => ((z.1,z.2.1),z.2.2))
      (μ.prod (ν.prod ρ)) ((μ.prod ν).prod ρ) :=
  MeasurePreserving.symm _ (measurePreserving_prodAssoc μ ν ρ)

def prepend (z : Point × Tape) : Tape
  | 0 => z.1
  | i+1 => z.2 i

theorem prepend_mp (μ : ℕ → Measure Point) [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving prepend ((μ 0).prod (Measure.infinitePi (fun i => μ (i+1))))
      (Measure.infinitePi μ) := by
  have hm : Measurable prepend := by
    refine Measurable.of_eval ?_
    rintro (_|i)
    · exact measurable_fst
    · exact (measurable_pi_apply i).comp measurable_snd
  refine ⟨hm,Measure.eq_infinitePi _ ?_⟩
  intro s t ht
  let T (k : ℕ) := if k ∈ s then t k else univ
  have hT (k : ℕ) : MeasurableSet (T k) := by unfold T; split_ifs; exact ht k; exact .univ
  have he : prepend ⁻¹' ((s : Set ℕ).pi t) =
      T 0 ×ˢ univ.pi (fun i => T (i+1)) := by
    ext z
    constructor
    · intro hz
      have hh (i : ℕ) : prepend z i ∈ T i := by
        by_cases hi : i ∈ s
        · rw [show T i = t i from ite_eq_left hi]
          exact hz i hi
        · simp [T,hi]
      exact ⟨hh 0,fun i _ => hh (i+1)⟩
    · rintro ⟨h0,h1⟩ (_|i) hi
      · simpa [prepend,T,show 0 ∈ s from hi] using h0
      · simpa [prepend,T,show i+1 ∈ s from hi] using h1 i trivial
  rw [Measure.map_apply hm (.pi s.countable_toSet fun i _ => ht i),he,Measure.prod_prod,
    Measure.infinitePi_pi_univ _ (fun i => hT (i+1))]
  let f (i : ℕ) := μ i (T i)
  have hf (i : ℕ) : f i ≤ 1 := prob_le_one
  have hh := ((ENNReal.multipliable_of_le_one hf).hasProd.tendsto_prod_nat).comp
    (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def,Finset.prod_range_succ',mul_comm _ (f 0)] at hh
  have ha := ENNReal.Tendsto.const_mul (a:=f 0)
    (ENNReal.multipliable_of_le_one (fun i => hf (i+1))).hasProd.tendsto_prod_nat
    (.inr ((hf 0).trans_lt ENNReal.one_lt_top).ne)
  refine (tendsto_nhds_unique ha hh).trans ?_
  rw [tprod_eq_prod (s:=s) (fun i hi => by simp [f,T,hi])]
  exact Finset.prod_congr rfl fun i hi => by simp [f,T,hi]

def slotPoint (b : Batch) : Point := ((b.2 0).1, batchMax b)

theorem measurable_slotPoint : Measurable slotPoint :=
  (show Measurable (fun b : Batch => (b.2 0).1) by fun_prop).prodMk measurable_batchMax

/-- The clock of the first tape position is available even for a count
of zero. It is independent of every amount and of the count. -/
theorem slotPoint_mp (ν : Law) [IsFiniteMeasure ν] :
    MeasurePreserving slotPoint (batchLaw ν) (uniform.prod (maxLaw ν)) := by
  let P := poissonMeasure (ν univ).toNNReal
  let ρ := normalize ν
  let Q := tape (uniform.prod ρ)
  let F (z : ℝ × (ℝ × Tape) × ℕ) : Batch :=
    (z.2.2,prepend ((z.1,z.2.1.1),z.2.1.2))
  have h1 : MeasurePreserving (fun z : ℝ × ℝ × Tape => prepend ((z.1,z.2.1),z.2.2))
      (uniform.prod (ρ.prod Q)) Q :=
    (prepend_mp (fun _ => uniform.prod ρ)).comp (split_mp uniform ρ Q)
  have hf : MeasurePreserving F (uniform.prod ((ρ.prod Q).prod P)) (batchLaw ν) :=
    (swap_mp Q P).comp ((h1.prod (MeasurePreserving.id P)).comp (split_mp uniform (ρ.prod Q) P))
  let M (w : (ℝ × Tape) × ℕ) := batchMax (F (0,w))
  have hm : Measurable M :=
    measurable_batchMax.comp (hf.measurable.comp measurable_prodMk_left)
  have he (z : ℝ × (ℝ × Tape) × ℕ) : batchMax (F z) = M z.2 := by
    have hh (i : ℕ) : ((F z).2 i).2 = ((F (0,z.2)).2 i).2 := by cases i <;> rfl
    apply le_antisymm
    · rw [batchMax_le_iff]
      have ht := (batchMax_le_iff (F (0,z.2)) (M z.2)).mp le_rfl
      exact ⟨ht.1,fun i hi => (hh i).trans_le (ht.2 i hi)⟩
    · unfold M
      rw [batchMax_le_iff]
      have ht := (batchMax_le_iff (F z) (batchMax (F z))).mp le_rfl
      exact ⟨ht.1,fun i hi => (hh i).symm.trans_le (ht.2 i hi)⟩
  have hM : MeasurePreserving M ((ρ.prod Q).prod P) (maxLaw ν) := by
    refine ⟨hm,?_⟩
    have hpres : MeasurePreserving batchMax (batchLaw ν) (maxLaw ν) :=
      ⟨measurable_batchMax,rfl⟩
    have hh := (hpres.comp hf).map_eq
    rw [show batchMax ∘ F = M ∘ Prod.snd from funext he,← Measure.map_map hm measurable_snd,
      Measure.map_snd_prod,measure_univ,one_smul] at hh
    exact hh
  refine ⟨measurable_slotPoint,?_⟩
  rw [← hf.map_eq,Measure.map_map measurable_slotPoint hf.measurable]
  have he' : slotPoint ∘ F = Prod.map id M := by
    funext z
    exact Prod.ext rfl (he z)
  rw [he']
  exact ((MeasurePreserving.id uniform).prod hM).map_eq

end Sharp.PS.Slots
