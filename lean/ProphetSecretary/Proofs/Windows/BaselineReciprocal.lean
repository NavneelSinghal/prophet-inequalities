module

public import ProphetSecretary.Proofs.Windows.Covariance

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology BigOperators

namespace Sharp.Windows
open Profile Length Percentile

theorem reciprocal {n : ℕ} {A : System n} (ha : A.base) {y : ℝ} (hy : y ∈ unit) :
    1 / A.F y = 1 / A.g - A.Δ y := by
  have h : Length.Bounded A (A.time 1) :=
    ⟨(regular ha).bound.meas, fun i u => ⟨((regular ha).bound.bound i u).1, duration_le ha i u⟩⟩
  have he : 1 - A.S (A.time y) = A.g * A.Δ y := by
    rw [h.product_identity, System.Δ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = A.g * excess A y i
    rw [← hazard_weighted ha i hy]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le (time_mono ha hy ⟨zero_le_one,le_rfl⟩ hy.2)] at hv
    have hp := (Bpos ha i ((time_nonneg ha hy).trans hv.1)).ne'
    simp only [System.S, System.others, hazard]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc, mul_div_cancel₀ _ hp]
  have hg := ha.2.2.1.1
  rw [System.F, one_div, inv_div]
  field_simp
  linarith

end Sharp.Windows
