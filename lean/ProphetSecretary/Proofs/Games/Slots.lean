module

public import ProphetSecretary.Extremal
public import ProphetSecretary.Proofs.IID.Batch
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real ProbabilityTheory Filter
open scoped ENNReal NNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Slots

/-- Average the probability of an event holding for all n marks over the
Poisson count. This includes rate zero and a success probability of zero. -/
theorem poisson_pgf (r : ℝ≥0) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    (∫⁻ n, p ^ n ∂poissonMeasure r) = ENNReal.ofReal (exp (-r + r * p.toReal)) := by
  have hs := (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * p.toReal)).mul_left
    (exp (-(r : ℝ)))
  rw [← exp_eq_exp_ℝ] at hs
  rw [lintegral_countable', exp_add,
    ← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable]
  refine tsum_congr fun n => ?_
  rw [poissonMeasure_singleton, ← ENNReal.ofReal_toReal hp, ENNReal.toReal_ofReal
    ENNReal.toReal_nonneg, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (by positivity), mul_pow]
  congr 1
  ring

def batchMax (b : Batch) : ℝ := sSup (insert 0 (Prod.snd '' cloud b))

theorem batchMax_le_iff (b : Batch) (x : ℝ) :
    batchMax b ≤ x ↔ 0 ≤ x ∧ ∀ i < b.1, (b.2 i).2 ≤ x := by
  have hb : (cloud b).Finite := (finite_Iio b.1).image b.2
  rw [batchMax, csSup_le_iff ((hb.image _).insert _).bddAbove (insert_nonempty _ _)]
  simp [cloud]

theorem measurable_batchMax : Measurable batchMax := by
  apply measurable_from_prod_countable_right
  intro n
  apply measurable_of_Iic
  intro x
  simp only [preimage, mem_Iic, batchMax_le_iff]
  simp_rw [ofPred_and, ofPred_forall]
  exact (MeasurableSet.const _).inter (.iInter fun i => .iInter fun _ =>
    (show Measurable (fun w : Cloud.Tape => (w i).2) by fun_prop) measurableSet_Iic)

scoped instance maxLaw_prob (ν : Law) [IsFiniteMeasure ν] :
    IsProbabilityMeasure (maxLaw ν) := by
  constructor
  change ((batchLaw ν).map batchMax) _ = _
  rw [Measure.map_apply measurable_batchMax MeasurableSet.univ, preimage_univ,
    measure_univ]

/-- At a nonnegative threshold x, the maximum is at most x precisely when
no sampled amount lies in the open tail. See ps/limits.tex, Lemma lem:slots. -/
theorem maxLaw_Iic (ν : Law) [IsFiniteMeasure ν] {x : ℝ} (hx : 0 ≤ x) :
    maxLaw ν (Iic x) = ENNReal.ofReal (exp (-ν.real (Ioi x))) := by
  let ρ := uniform.prod (normalize ν)
  let A : Set (ℝ × ℝ) := univ ×ˢ Iic x
  have ha : MeasurableSet A := MeasurableSet.univ.prod measurableSet_Iic
  have hpre (n : ℕ) : Prod.mk n ⁻¹' (batchMax ⁻¹' Iic x) =
      (↑(Finset.range n) : Set ℕ).pi (fun _ => A) := by
    ext w
    simp [batchMax_le_iff, hx, A, Set.mem_pi]
  have htail : ν.real univ * (ρ A).toReal = ν.real (Iic x) := by
    have H := congrArg (fun μ : Measure (ℝ × ℝ) => μ A) (Cloud.point_factor ν)
    simp only [A, Measure.prod_prod, smul_apply, smul_eq_mul, measure_univ, one_mul] at H
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_mul, H]
    simp [ρ, A, Measure.prod_prod]
  change ((batchLaw ν).map batchMax) _ = _
  rw [Measure.map_apply measurable_batchMax measurableSet_Iic, batchLaw,
    Measure.prod_apply (measurable_batchMax measurableSet_Iic)]
  simp_rw [hpre, Measure.infinitePi_pi _ (fun _ _ => ha), Finset.prod_const, Finset.card_range]
  rw [poisson_pgf _ (ρ A) (measure_ne_top _ _), ENNReal.coe_toNNReal_eq_toReal]
  change ENNReal.ofReal (exp (-ν.real univ + ν.real univ * (ρ A).toReal)) = _
  rw [htail, ← compl_Iic, measureReal_compl measurableSet_Iic, neg_sub, sub_eq_neg_add]

theorem maxLaw_Iic_neg (ν : Law) {x : ℝ} (hx : x < 0) : maxLaw ν (Iic x) = 0 := by
  change ((batchLaw ν).map batchMax) _ = _
  rw [Measure.map_apply measurable_batchMax measurableSet_Iic]
  simp [preimage, batchMax_le_iff, hx.not_ge]

def vectorMax {N : ℕ} (x : Fin N → ℝ) := sSup (insert 0 (range x))

theorem vectorMax_le_iff {N : ℕ} (x : Fin N → ℝ) (t : ℝ) :
    vectorMax x ≤ t ↔ 0 ≤ t ∧ ∀ i, x i ≤ t := by
  rw [vectorMax, csSup_le_iff ((finite_range x).insert _).bddAbove (insert_nonempty _ _)]
  simp

theorem measurable_vectorMax {N : ℕ} : Measurable (vectorMax (N := N)) := by
  apply measurable_of_Iic
  intro x
  simp only [preimage, mem_Iic, vectorMax_le_iff]
  simp_rw [ofPred_and, ofPred_forall]
  exact (MeasurableSet.const _).inter (.iInter fun i =>
    measurable_pi_apply i measurableSet_Iic)

theorem inv_finite (ν : Law) [IsFiniteMeasure ν] {m : ℕ} (hm : 1 ≤ m) :
    IsFiniteMeasure ((m : ℝ≥0∞)⁻¹ • ν) := by
  constructor
  rw [smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by positivity)) (measure_lt_top ν _)

/-- The first equality in Lemma lem:slots in ps/limits.tex. The N independent Poisson samples
have total rate N/m times the original rate, including when N is zero. -/
theorem maxLaw_eq (ν : Law) [IsFiniteMeasure ν] (m N : ℕ) (hm : 1 ≤ m) :
    maxLaw (ENNReal.ofReal ((N:ℝ)/m) • ν) =
      (Measure.pi (fun _ : Fin N => maxLaw ((m : ℝ≥0∞)⁻¹ • ν))).map
        (fun x => sSup (insert 0 (range x))) := by
  let := inv_finite ν hm
  let : IsFiniteMeasure (ENNReal.ofReal ((N:ℝ)/m) • ν) :=
    ⟨by rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _)⟩
  apply Measure.ext_of_Iic
  intro x
  change _ = (Measure.pi (fun _ : Fin N => maxLaw ((m : ℝ≥0∞)⁻¹ • ν))).map vectorMax (Iic x)
  rw [Measure.map_apply measurable_vectorMax measurableSet_Iic]
  by_cases hx : 0 ≤ x
  · have he : vectorMax (N := N) ⁻¹' Iic x = univ.pi (fun _ => Iic x) := by
      ext w
      simp [vectorMax_le_iff, hx, Pi.le_def]
    rw [he, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      maxLaw_Iic _ hx, maxLaw_Iic _ hx, ← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]
    simp only [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (show 0 ≤ (N:ℝ) / m by positivity), ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    congr 2
    ring
  · rw [maxLaw_Iic_neg _ (lt_of_not_ge hx)]
    simp [preimage, vectorMax_le_iff, hx]

end Sharp.PS.Slots
