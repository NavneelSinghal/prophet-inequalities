module

public import ProphetSecretary.Proofs.Games.SlotsProduct
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real ProbabilityTheory Filter
open scoped ENNReal NNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Slots
open Cloud

def trim (n : ℕ) (w : Tape) : Tape := fun i => if i < n then w i else (0,0)
def trimBatch (b : Batch) : Batch := (b.1, trim b.1 b.2)

theorem measurable_trim (n : ℕ) : Measurable (trim n) :=
  Measurable.of_eval fun i => Measurable.ite (MeasurableSet.const _) (measurable_pi_apply i)
    measurable_const

theorem measurable_trimBatch : Measurable trimBatch := by
  apply measurable_from_prod_countable_right
  intro n
  exact measurable_const.prodMk (measurable_trim n)

theorem cloud_trimBatch (b : Batch) : cloud (trimBatch b) = cloud b := by
  ext p
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,hi,(ite_eq_left hi).symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,hi,ite_eq_left hi⟩

theorem trimmed_tape_le (n : ℕ) {μ ν : Measure Point} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {c : ℝ≥0∞} (h : c • μ ≤ ν) :
    c^n • (tape μ).map (trim n) ≤ (tape ν).map (trim n) := by
  let f (i : ℕ) (x : Point) := if i < n then x else (0,0)
  have hf (i : ℕ) : Measurable (f i) := by unfold f; split_ifs <;> fun_prop
  let d (i : ℕ) := if i < n then c else 1
  have he : c^n = ∏' i, d i := by
    rw [tprod_eq_prod (s:=Finset.range n) (fun i hi => ite_eq_right (show ¬i < n from by simpa using hi)),
      Finset.prod_congr (s₂:=Finset.range n) (g:=fun _ => c) rfl
        (fun i hi => ite_eq_left (Finset.mem_range.mp hi)), Finset.prod_const, Finset.card_range]
  have hp (ρ : Measure Point) [IsProbabilityMeasure ρ] (i : ℕ) :
      IsProbabilityMeasure (ρ.map (f i)) :=
    (Measure.isProbabilityMeasure_map_iff (hf i).aemeasurable).mpr inferInstance
  have ht (ρ : Measure Point) [IsProbabilityMeasure ρ] :
      (tape ρ).map (trim n) = Measure.infinitePi (fun i => ρ.map (f i)) :=
    Measure.infinitePi_map_pi _ hf
  rw [ht,ht,he]
  apply infinitePi_le
  intro i
  by_cases hi : i < n
  · simpa [f,d,hi] using h
  · simp [f,d,hi,Measure.map_const]

variable (μ ν : Law) [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem normalized_point_le (h : (μ+ν) univ ≠ 0) :
    (μ univ / (μ+ν) univ) • (uniform.prod (normalize μ)) ≤ uniform.prod (normalize (μ+ν)) := by
  have he : uniform.prod μ ≤ uniform.prod (μ+ν) := Measure.prod_mono le_rfl
    (fun s => by rw [add_apply]; exact le_add_right le_rfl)
  rw [point_factor μ,point_factor (μ+ν)] at he
  intro T
  apply (ENNReal.mul_le_mul_iff_right h (measure_ne_top (μ+ν) _)).mp
  rw [smul_apply,smul_eq_mul,← mul_assoc,ENNReal.mul_div_cancel h (measure_ne_top _ _)]
  exact he T

theorem poisson_mass_eq (h : (μ+ν) univ ≠ 0) (n : ℕ) :
    ENNReal.ofReal (exp (-ν.real univ)) * poissonMeasure (μ univ).toNNReal {n} =
      (μ univ / (μ+ν) univ)^n * poissonMeasure ((μ+ν) univ).toNNReal {n} := by
  have hp : μ univ / (μ+ν) univ ≠ ∞ := ENNReal.div_ne_top (measure_ne_top _ _) h
  have he := congrArg ENNReal.toReal (ENNReal.div_mul_cancel (b:=μ univ) h
    (measure_ne_top _ _))
  rw [ENNReal.toReal_mul] at he
  rw [poissonMeasure_singleton,poissonMeasure_singleton,
    ← ENNReal.ofReal_toReal hp, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [ENNReal.coe_toNNReal_eq_toReal]
  have ha : exp (-(μ+ν).real univ) = exp (-ν.real univ) * exp (-μ.real univ) := by
    rw [measureReal_add_apply, neg_add, exp_add,mul_comm]
  unfold Measure.real at ha ⊢
  rw [ha]
  have he' := congrArg (fun x => x ^ n) he
  simp only [mul_pow] at he'
  rw [← he']
  ring

/-- After unused marks are hidden, adding a finite intensity preserves the
original sample law on the event of no new point. This gives a lower bound
on the new law on every measurable set, even for zero original rate. -/
theorem trimmed_batch_le :
    ENNReal.ofReal (exp (-ν.real univ)) • (batchLaw μ).map trimBatch ≤
      (batchLaw (μ+ν)).map trimBatch := by
  by_cases h : (μ+ν) univ = 0
  · rw [add_apply, add_eq_zero] at h
    have hz := Measure.measure_univ_eq_zero.mp h.2
    simp [hz]
  apply Measure.le_iff.mpr
  intro T hT
  rw [smul_apply,smul_eq_mul,Measure.map_apply measurable_trimBatch hT,
    Measure.map_apply measurable_trimBatch hT,batchLaw,batchLaw,
    Measure.prod_apply (measurable_trimBatch hT),Measure.prod_apply (measurable_trimBatch hT),
    lintegral_countable', lintegral_countable', ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n => ?_
  have h' := (trimmed_tape_le n (normalized_point_le μ ν h)) (Prod.mk n ⁻¹' T)
  rw [smul_apply,smul_eq_mul,Measure.map_apply (measurable_trim n) (measurable_prodMk_left hT),
    Measure.map_apply (measurable_trim n) (measurable_prodMk_left hT)] at h'
  rw [mul_left_comm,poisson_mass_eq μ ν h,← mul_assoc,mul_comm _ ((_ / _) ^ n)]
  exact mul_le_mul_left h' _

end Sharp.PS.Slots
