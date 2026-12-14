module

public import ProphetSecretary.Proofs.Fixed.CopyHazard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.Copy
open Loss
variable {F : Reduction} {φ : Fn} {z t : ℝ}

theorem terminal_int (h : F.base) (hr : Regular F) :
    IntervalIntegrable (terminal F) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  let g (z : ℝ) :=
    survive F F.labels (z,F.plan.stop z) * (F.plan.stop z + if z ≤ F.a then F.d else 0)
  have hm : Measurable g :=
    ((survive_meas h hr Subset.rfl).comp (measurable_id.prodMk (stop_meas F.plan))).mul
      ((stop_meas F.plan).add (Measurable.ite (measurableSet_le measurable_id measurable_const)
        measurable_const measurable_const))
  have he : g =ᵐ[uniform] terminal F := by
    filter_upwards [uniform_mem] with z hz
    unfold g
    rw [terminal,survive_eq (stop_mem F.plan hz)]
  refine Integrable.of_bound (hm.aestronglyMeasurable.congr he) (1+‖F.d‖) ?_
  filter_upwards [uniform_mem,he] with z hz he'
  rw [← he']
  unfold g
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _)
      (norm_le (survive_mem h hr Subset.rfl _))).trans ((norm_add_le _ _).trans
    (add_le_add (norm_le (stop_mem F.plan hz)) ?_))
  split <;> simp

end Sharp.Fixed.Copy
