module

public import ProphetSecretary.Proofs.Fixed.LossBasic
public import ProphetSecretary.Proofs.Games.Rate

/-! The finite sum of logarithmic tail measures in fix.tex:372–378. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Fixed.Copy
open Loss

variable {F : Reduction}

private theorem finite_labels (h : F.base) : F.labels.Finite :=
  h.2.2.1.subset fun _ hi => hi.1

theorem total_finite (h : F.base) : IsFiniteMeasure F.logTotal := by
  let := (finite_labels h).fintype
  constructor
  rw [Reduction.logTotal,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun i _ => (log_finite h i.property).measure_univ_lt_top

theorem total_real (h : F.base) (A : Set ℝ) :
    F.logTotal.real A = ∑' i : F.labels, (F.logLaw i.val).real A := by
  let := (finite_labels h).fintype
  rw [measureReal_def,Reduction.logTotal,Measure.sum_apply_of_countable,
    tsum_fintype,tsum_fintype,ENNReal.toReal_sum]
  · rfl
  · intro i _
    have := log_finite h i.property
    exact measure_ne_top _ _

theorem total_tail (h : F.base) {y : ℝ} (hy : 0 ≤ y) :
    F.logTotal.real (Ioi y) = ∑' i : F.labels, F.logTail i y := by
  rw [total_real h]
  exact tsum_congr fun i => log_tail h i.property hy

theorem total_mass (h : F.base) : F.logTotal.real univ = F.l := by
  let := (finite_labels h).fintype
  obtain ⟨B,hB⟩ := h.1.1.1
  have : IsFiniteMeasure F.E.G.ν := by rw [h.2.1]; infer_instance
  have hq : F.E.q = ∏' i : F.labels, (1-F.E.pᵢ i) := by
    rw [Normal.q_eq hB,h.2.1]
    simp [Reduction.labels]
  rw [total_real h,Reduction.l,Normal.rate,hq,tsum_fintype,tprod_fintype,
    Real.log_prod,← Finset.sum_neg_distrib]
  · exact Finset.sum_congr rfl fun i _ => log_mass h i.property
  · exact fun i _ => (sub_pos.mpr (success_mem h i.property).2).ne'

theorem total_exp (h : F.base) {y : ℝ} (hy : 0 ≤ y) :
    exp (-F.logTotal.real (Ioi y)) = ∏' i : F.labels, (1-F.tail i y) := by
  let := (finite_labels h).fintype
  rw [total_tail h hy,tsum_fintype,← Finset.sum_neg_distrib,Real.exp_sum,tprod_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Reduction.logTail,neg_neg]
  exact exp_log (sub_pos.mpr ((tail_mem h i.property hy).2.trans_lt (success_mem h i.property).2))

end Sharp.Fixed.Copy
