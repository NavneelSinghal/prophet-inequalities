module

public import ProphetSecretary.Proofs.Games.Next
public import ProphetSecretary.Proofs.Games.NextLabels

/-! After conditioning on no points before or at the cutoff, the remaining
Poisson batch is a fresh batch on the shorter interval. Compare void
probabilities to identify its law as a set of observed points. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real ProbabilityTheory
open scoped ENNReal Classical Sharp.Cloud

namespace Sharp.PS.Next
open Cloud Slots

private def future (t : ℝ) : Set Point := Ioi t ×ˢ univ

private theorem future_meas (t : ℝ) : MeasurableSet (future t) :=
  measurableSet_Ioi.prod MeasurableSet.univ

private theorem after_eq (t : ℝ) : afterBatch t = avoid (future t)ᶜ := by
  ext b
  simp [afterBatch,avoid,disjoint_left,future]

theorem afterBatch_meas (t : ℝ) : MeasurableSet (afterBatch t) := by
  rw [after_eq]
  exact avoid_measurable (future_meas t).compl

variable (ν : Law) [IsFiniteMeasure ν] {t : ℝ}

private theorem point_after (ht : t ∈ Ico 0 1) :
    (uniform.prod ν).restrict (future t) =
      (uniform.prod (ENNReal.ofReal (1-t) • ν)).map (later t) := by
  rw [Measure.prod_smul_right,point_factor ν,Measure.restrict_smul,
    future,later_map (normalize ν) ht,Measure.map_smul _ (later_meas t).aemeasurable,
    Measure.map_smul _ (later_meas t).aemeasurable,smul_comm]

private theorem after_mass (t : ℝ) : batchLaw ν (afterBatch t) ≠ 0 := by
  rw [after_eq,avoid_probability _ (future_meas t).compl]
  exact (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'

private theorem future_finite (t : ℝ) : IsFiniteMeasure (ENNReal.ofReal (1-t) • ν) := by
  constructor
  rw [smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private theorem batch_void (ht : t ∈ Ico 0 1) {A : Set Point} (hA : MeasurableSet A) :
    cond (batchLaw ν) (afterBatch t) (avoid A) =
      batchLaw (ENNReal.ofReal (1-t) • ν) (avoid (later t ⁻¹' A)) := by
  have := future_finite ν t
  have he : avoid A ∩ afterBatch t = avoid ((future t)ᶜ ∪ (A ∩ future t)) := by
    rw [after_eq,union_inter_distrib_left,compl_union_self,inter_univ]
    ext b
    simp [avoid,and_comm]
  have hd : Disjoint (future t)ᶜ (A ∩ future t) :=
    disjoint_compl_left.mono_right inter_subset_right
  have hm := hA.inter (future_meas t)
  have heq : (uniform.prod ν).real (A ∩ future t) =
      (uniform.prod (ENNReal.ofReal (1-t) • ν)).real (later t ⁻¹' A) := by
    rw [← measureReal_restrict_apply hA,point_after ν ht,
      map_measureReal_apply (later_meas t) hA]
  have hp := after_mass ν t
  have hf := measure_ne_top (batchLaw ν) (afterBatch t)
  rw [ProbabilityTheory.cond,smul_apply,smul_eq_mul,Measure.restrict_apply (avoid_measurable hA),he,
    avoid_probability _ ((future_meas t).compl.union hm),measureReal_union hd hm,
    heq,neg_add,exp_add,ENNReal.ofReal_mul (exp_pos _).le,
    ← avoid_probability ν (future_meas t).compl,← after_eq,
    ENNReal.inv_mul_cancel_left hp hf,avoid_probability _ (later_meas t hA)]

theorem batch_after (ht : t ∈ Ico 0 1) :
    ∃ a : ℝ≥0∞, ∀ f : Set (ℝ × ℝ) → ℝ≥0∞, Measurable (fun b => f (cloud b)) →
      (∫⁻ b in afterBatch t, f (cloud b) ∂batchLaw ν) =
        a * (∫⁻ b, f (later t '' cloud b) ∂batchLaw (ENNReal.ofReal (1-t) • ν)) := by
  let μ := cond (batchLaw ν) (afterBatch t)
  let σ := ENNReal.ofReal (1-t) • ν
  have : IsProbabilityMeasure μ := cond_isProbabilityMeasure (after_mass ν t)
  have : IsFiniteMeasure σ := future_finite ν t
  have hc (b : Batch) : (cloud b).Finite := (finite_Iio b.1).image b.2
  have he (A : ℕ → Set Point) (hA : ∀ i, MeasurableSet (A i)) :
      μ (miss (fun b _ => cloud b) A) =
        batchLaw σ (miss (fun b _ => later t '' cloud b) A) := by
    have hu := batch_void ν ht (MeasurableSet.iUnion hA)
    simpa only [miss,avoid,disjoint_image_left,disjoint_iUnion_right,preimage_iUnion] using hu
  obtain ⟨ρ,hρ,h₁,h₂,heq⟩ := couple_bands (μ:=μ) (ν:=batchLaw σ)
    (fun b _ => cloud b) (fun b _ => later t '' cloud b)
    (fun b _ => hc b) (fun b _ => (hc b).image _)
    (fun _ _ hA => avoid_measurable hA)
    (fun _ A hA => by
      simp only [disjoint_image_left]
      exact avoid_measurable (later_meas t hA)) he
  refine ⟨batchLaw ν (afterBatch t),fun f hf => ?_⟩
  have hm : Measurable (fun b : Batch => f (later t '' cloud b)) := by
    let shift : Batch → Batch := fun b => (b.1,fun i => later t (b.2 i))
    have hs : Measurable shift := measurable_fst.prodMk (Measurable.of_eval fun i =>
      (later_meas t).comp ((measurable_pi_apply i).comp measurable_snd))
    simpa only [shift,Function.comp_def,cloud,image_image] using hf.comp hs
  have hl : (∫⁻ b, f (cloud b) ∂μ) = ∫⁻ b, f (later t '' cloud b) ∂batchLaw σ := by
    rw [← h₁.lintegral_comp hf,← h₂.lintegral_comp hm]
    apply lintegral_congr_ae
    filter_upwards [heq] with z hz
    exact congrArg f (congrFun hz 0)
  rw [← hl]
  unfold μ ProbabilityTheory.cond
  rw [lintegral_smul_measure,smul_eq_mul,
    ← mul_assoc,ENNReal.mul_inv_cancel (after_mass ν t) (measure_ne_top _ _),one_mul]

end Sharp.PS.Next
