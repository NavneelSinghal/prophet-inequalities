module

public import ProphetSecretary.Proofs.Games.SlotsMaximum

@[expose] public section
noncomputable section
open MeasureTheory Set Real ProbabilityTheory Filter
open scoped ENNReal NNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Slots

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]

/-- Separate the common mass of two laws by marking it with a flag. -/
def flag (μ ν : Measure α) (c : ℝ≥0∞) :=
  (ν - c • μ).map (Prod.mk false) + (c • μ).map (Prod.mk true)

theorem flag_total {μ ν : Measure α} {c : ℝ≥0∞} [IsProbabilityMeasure ν]
    (h : c • μ ≤ ν) : (flag μ ν c).map Prod.snd = ν := by
  have : IsFiniteMeasure (c • μ) := ⟨(h _).trans_lt (measure_lt_top ν _)⟩
  rw [flag, Measure.map_add _ _ measurable_snd, Measure.map_map measurable_snd
    measurable_prodMk_left, Measure.map_map measurable_snd measurable_prodMk_left]
  change (ν - c • μ).map id + (c • μ).map id = ν
  rw [Measure.map_id, Measure.map_id, Measure.sub_add_cancel_of_le h]

theorem flag_true (μ ν : Measure α) (c : ℝ≥0∞) {T : Set α} (hT : MeasurableSet T) :
    flag μ ν c ({true} ×ˢ T) = c * μ T := by
  have h := (measurableSet_singleton true).prod hT
  rw [flag, add_apply, Measure.map_apply measurable_prodMk_left h,
    Measure.map_apply measurable_prodMk_left h]
  simp [preimage,smul_apply,smul_eq_mul]

/-- If each coordinate of the second product contains at least a fraction
cᵢ of the corresponding coordinate law of the first, the product contains
at least the product of those fractions. This is the event that all flags
select the common laws. -/
theorem infinitePi_le (μ ν : ℕ → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] (c : ℕ → ℝ≥0∞) (h : ∀ i, c i • μ i ≤ ν i) :
    (∏' i, c i) • Measure.infinitePi μ ≤ Measure.infinitePi ν := by
  have hc (i : ℕ) : c i ≤ 1 := by
    simpa [smul_apply,smul_eq_mul] using h i univ
  let C := ∏' i, c i
  have hfin : C ≠ ∞ := ((tprod_le_one hc).trans_lt ENNReal.one_lt_top).ne
  by_cases hz : C = 0
  · change C • _ ≤ _
    rw [hz, zero_smul]
    exact bot_le
  let ρ (i : ℕ) := flag (μ i) (ν i) (c i)
  have hp (i : ℕ) : IsProbabilityMeasure (ρ i) := by
    rw [← Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable, flag_total (h i)]
    infer_instance
  let f (z : ℕ → Bool × α) := fun i => (z i).2
  have hf : Measurable f := by unfold f; fun_prop
  let E := univ.pi (fun _ : ℕ => ({true} : Set Bool) ×ˢ (univ : Set α))
  let M := Measure.infinitePi ρ
  have hmap : M.map f = Measure.infinitePi ν := by
    unfold M f ρ
    rw [Measure.infinitePi_map_pi _ (f:=fun _ => Prod.snd) (fun _ => measurable_snd)]
    simp_rw [flag_total (h _)]
  have he : C⁻¹ • (M.restrict E).map f = Measure.infinitePi μ := by
    apply Measure.eq_infinitePi
    intro s t ht
    have hm : MeasurableSet ((s : Set ℕ).pi t) := .pi s.countable_toSet (fun i _ => ht i)
    let T (i : ℕ) := if i ∈ s then t i else univ
    have hT (i : ℕ) : MeasurableSet (T i) := by
      unfold T
      split_ifs
      · exact ht i
      · exact .univ
    have hpre : f ⁻¹' ((s : Set ℕ).pi t) ∩ E =
        univ.pi (fun i => {true} ×ˢ T i) := by
      ext z
      simp only [mem_inter_iff, mem_preimage, f, E, T, Set.mem_pi, Finset.mem_coe, mem_prod,
        mem_univ, and_true, forall_const]
      constructor
      · rintro ⟨ha,hb⟩ i
        refine ⟨hb i,?_⟩
        split_ifs with hi
        · exact ha i hi
        · trivial
      · intro hh
        exact ⟨fun i hi => by simpa [hi] using (hh i).2,fun i => (hh i).1⟩
    have hprod : (∏' i, μ i (T i)) = ∏ i ∈ s, μ i (t i) := by
      rw [tprod_eq_prod (s:=s) (fun i hi => by simp [T,hi])]
      exact Finset.prod_congr rfl fun i hi => by simp [T,hi]
    rw [smul_apply, smul_eq_mul, Measure.map_apply hf hm, Measure.restrict_apply (hf hm), hpre,
      Measure.infinitePi_pi_univ _ (fun i => (measurableSet_singleton true).prod (hT i))]
    simp_rw [ρ,flag_true _ _ _ (hT _)]
    rw [tprod_mul_prob hc (fun _ => prob_le_one), hprod, ← mul_assoc, ENNReal.inv_mul_cancel hz hfin,
      one_mul]
  have hle : (M.restrict E).map f ≤ M.map f := Measure.map_mono Measure.restrict_le_self hf
  rw [← he, ← hmap, smul_smul, ENNReal.mul_inv_cancel hz hfin, one_smul]
  exact hle

theorem prod_le_right (μ : Measure α) [IsProbabilityMeasure μ] {ρ σ : Measure β}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ] {c : ℝ≥0∞} (h : c • ρ ≤ σ) :
    c • μ.prod ρ ≤ μ.prod σ := by
  have : IsFiniteMeasure (c • ρ) := ⟨(h _).trans_lt (measure_lt_top σ _)⟩
  have he : c • μ.prod ρ = μ.prod (c • ρ) := by
    symm
    apply Measure.prod_eq
    intro s t _ _
    rw [smul_apply,smul_eq_mul,Measure.prod_prod,smul_apply,smul_eq_mul,mul_left_comm]
  rw [he]
  exact Measure.prod_mono le_rfl h

end Sharp.PS.Slots
