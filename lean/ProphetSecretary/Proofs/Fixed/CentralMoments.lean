module

public import ProphetSecretary.Proofs.Fixed.CentralData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.Central
open Loss
variable {F : Reduction} {ν : Law} {z : ℝ} {i : ℕ}
open Loss
attribute [local instance] uniform_prob
variable {x y : ℝ}

theorem length_mem (p : Schedule) (x : ℝ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    p.totalLength x u ∈ Icc (0:ℝ) 1 := by
  have hr : p.r x ∈ unit := by
    rw [Schedule.r,intervalIntegral.integral_of_le zero_le_one]
    exact unit_mean (μ:=uniform) (fun _ => ind_mem _)
  have hh : p.h x ∈ unit := by
    rw [Schedule.h,intervalIntegral.integral_of_le zero_le_one]
    exact unit_mean (μ:=uniform) (fun _ => ind_mem _)
  unfold Schedule.totalLength
  split
  · exact ⟨le_max_right _ _,max_le ((sub_le_self _ hu.1).trans hr.2) zero_le_one⟩
  · exact ⟨hr.1.trans (le_max_left _ _),max_le hr.2 ((min_le_right _ _).trans hu.2)⟩

theorem length_meas (p : Schedule) (x : ℝ) : Measurable (p.totalLength x) :=
  Measurable.ite (measurableSet_le measurable_id measurable_const)
    ((measurable_const.sub measurable_id).max measurable_const)
    (measurable_const.max (measurable_const.min measurable_id))

theorem length_int (p : Schedule) (x : ℝ) :
    IntervalIntegrable (p.totalLength x) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact Integrable.of_bound (length_meas p x).aestronglyMeasurable 1
    (uniform_mem.mono fun _ hu => norm_le (length_mem p x hu))

theorem square_int (p : Schedule) (x : ℝ) :
    IntervalIntegrable (fun u => (p.totalLength x u)^2) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine Integrable.of_bound ((length_meas p x).pow_const 2).aestronglyMeasurable 1 ?_
  filter_upwards [uniform_mem] with u hu
  rw [norm_pow]
  simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_le (length_mem p x hu)) 2

theorem length_mono (h : F.base) (hxy : x ≤ y) (u : ℝ) :
    (affine F.l F.a).totalLength x u ≤ (affine F.l F.a).totalLength y u := by
  have hp := Linear.bellman (Gain.l_pos h)
    (show F.l < 1 by linarith [h.2.2.2.2.2.2.1.2]) (Gain.a_mem h)
  have hc {f : Fn} (hf : MonotoneOn f unit) :
      (∫ t in (0:ℝ)..1, ind (f t < x)) ≤ ∫ t in (0:ℝ)..1, ind (f t < y) := by
    have hz : (0:ℝ) ∈ unit := ⟨le_rfl,zero_le_one⟩
    have ho : (1:ℝ) ∈ unit := ⟨zero_le_one,le_rfl⟩
    exact intervalIntegral.integral_mono_on zero_le_one (cut_int hf x hz ho zero_le_one)
      (cut_int hf y hz ho zero_le_one) (fun _ _ => ind_le fun ht => ht.trans_le hxy)
  unfold Schedule.totalLength
  split
  · exact max_le_max (sub_le_sub (hc hp.mono) le_rfl) le_rfl
  · exact max_le_max (hc hp.mono) (min_le_min (hc hp.spent) le_rfl)

end Sharp.Fixed.Central
