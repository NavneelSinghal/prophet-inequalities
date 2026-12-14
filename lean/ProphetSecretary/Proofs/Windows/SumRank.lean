module

public import ProphetSecretary.Proofs.Windows.SumLabel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The sum of rank charges in win.tex:626–646. Changing the order
of integration replaces the logarithmic weight of H by a weight on W. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Sum
open Variation Percentile
variable {n : ℕ} {A : System n} {a : Test} {p : Weights} {g : ℝ}

private theorem log_slice (x : ℝ) :
    (∫ y in x..1, -log y) = 1-x+x*log x := by
  rw [intervalIntegral.integral_neg,← intervalIntegral.integral_interval_sub_left
    (intervalIntegral.intervalIntegrable_log' (a:=0)) intervalIntegral.intervalIntegrable_log',
    integral_log_from_zero,integral_log_from_zero,log_one]
  ring

private theorem log_H (hp : p.valid g) :
    (∫ y in (0:ℝ)..1, -log y * p.H y) =
      ∫ x in (0:ℝ)..1, p.W x * (1-x+x*log x) := by
  let f (y x : ℝ) := if x ≤ y then -log y * p.W x else 0
  have hl : Integrable (fun y => -log y) uniform :=
    (intervalIntegral.intervalIntegrable_log' (a:=0) (b:=1)).neg.1
  have hi : Integrable (Function.uncurry f) (uniform.prod uniform) :=
    (hl.mul_prod (show Integrable p.W uniform from (W_int hp).1)).indicator
      (measurableSet_le measurable_snd measurable_fst)
  rw [← Key.uniform_interval,← Key.uniform_interval]
  refine Eq.trans (integral_congr_ae ?_) ((integral_integral_swap hi).trans (integral_congr_ae ?_))
  · filter_upwards [ae_open] with y hy
    change -log y * p.H y = ∫ x, (Iic y).indicator (fun z => -log y * p.W z) x ∂uniform
    rw [Key.lower_slice _ (Ioo_subset_Icc_self hy),intervalIntegral.integral_const_mul]
    rfl
  · filter_upwards [ae_open] with x hx
    have he : (fun y => f y x) =ᵐ[uniform] (Ioi x).indicator (fun y => -log y * p.W x) := by
      filter_upwards [Ioi_ae_eq_Ici (μ:=uniform) (a:=x)] with y hy
      exact if_congr hy.symm rfl rfl
    rw [integral_congr_ae he,Key.upper_slice _ (Ioo_subset_Icc_self hx),
      intervalIntegral.integral_mul_const,log_slice,mul_comm]

private theorem rank_eq (ha : A.base) (hav : a.valid) :
    (∑ i, rank A a i) = ∫ r in (0:ℝ)..1, -log r * a.p.Z r := by
  have hp := hav.2.2.2.1
  have hc : ContinuousOn a.p.Z unit := (Single.H_cont hp).add hp.2.2.2.2.2.2.1.1
  have hh := Key.rank_identity A ha.1 ha.2.1 (Grid.ext a.p.Z) (Grid.ext_cont hc).measurable
    (by
      obtain ⟨K,hK⟩ := (Grid.Reg.of_cont hc).bd
      exact ⟨K,fun x hx => by rw [Grid.ext_eq hx]; exact hK _ hx⟩)
  refine Eq.trans ?_ (hh.trans ?_)
  · refine Finset.sum_congr rfl fun i _ => intervalIntegral.integral_congr ?_
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have hr : A.ρ i t ∈ unit := ⟨measureReal_nonneg,measureReal_le_one⟩
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le (Grid.one_sub hr).2]
    exact fun _ hx => (Grid.ext_eq (Grid.mul_unit ht (Grid.sub_unit hr hx)) _).symm
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro x hx
    simp only [Grid.ext_eq hx]

theorem rank_total (ha : A.base) (hav : a.valid) :
    (∑ i, rank A a i) = (∫ y in (0:ℝ)..1, a.p.W y * (1-y+y*log y)) +
      ∫ r in (0:ℝ)..1, -log r * a.p.ℓ r := by
  have hp := hav.2.2.2.1
  have hi : IntervalIntegrable (fun y => -log y) volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'.neg
  have eq : uIcc (0:ℝ) 1 = unit := uIcc_of_le zero_le_one
  rw [rank_eq ha hav,← log_H hp,← intervalIntegral.integral_add
    (hi.mul_continuousOn (eq.symm ▸ Single.H_cont hp))
    (hi.mul_continuousOn (eq.symm ▸ hp.2.2.2.2.2.2.1.1))]
  simp only [Weights.Z,mul_add]

end Sharp.Windows.Sum
