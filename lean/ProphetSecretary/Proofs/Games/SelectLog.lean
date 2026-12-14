module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Integrability at the lower endpoint in the selection argument. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace Sharp.PS.Select

theorem log_simple (b : ℝ) : IntegrableOn (fun x : ℝ => Real.log x) (Ioc 0 b) :=
  (intervalIntegral.intervalIntegrable_log' (a := 0) (b := b)).1

private theorem log_sq (b : ℝ) : IntegrableOn (fun x : ℝ => log x ^ 2) (Ioc 0 b) := by
  have he := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero ((2 : ℕ) : ℝ)
    (show -(1:ℝ)/2 < 0 by norm_num)).bound one_pos
  obtain ⟨δ,hδ,hl⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  have hsmall : IntegrableOn (fun x : ℝ => log x ^ 2) (Ioo 0 δ) := by
    have hr := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := δ)
      (show -(1:ℝ) < -1/2 by norm_num)).1.mono_set Ioo_subset_Ioc_self
    refine Integrable.mono hr (measurable_log.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simpa only [Real.rpow_natCast,sq_abs,one_mul,mem_ofPred_eq] using hl hx
  have hlarge : IntegrableOn (fun x : ℝ => log x ^ 2) (Icc δ b) := by
    apply ContinuousOn.integrableOn_Icc
    exact (continuousOn_log.mono (show Icc δ b ⊆ ({0} : Set ℝ)ᶜ from
      fun _ hx => (lt_of_lt_of_le hδ hx.1).ne')).pow 2
  refine (hsmall.union hlarge).mono_set ?_
  intro x hx
  exact (lt_or_ge x δ).imp (fun h => ⟨hx.1,h⟩) (fun h => ⟨h,hx.2⟩)

theorem log_integrable (a b : ℝ) : IntegrableOn (fun x : ℝ => Real.log (a/x)^2) (Ioc 0 b) := by
  by_cases ha : a = 0
  · simp [ha]
  have hc : IntegrableOn (fun _ : ℝ => log a ^ 2) (Ioc 0 b) :=
    continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hh : IntegrableOn (fun x => log a ^ 2 - 2*log a * log x + log x ^ 2) (Ioc 0 b) :=
    (Integrable.sub hc (Integrable.const_mul (log_simple b) (2*log a))).add (log_sq b)
  refine hh.congr_fun (fun x hx => ?_) measurableSet_Ioc
  rw [Real.log_div ha hx.1.ne']
  ring

end Sharp.PS.Select
