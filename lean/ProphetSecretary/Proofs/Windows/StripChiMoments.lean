module

public import ProphetSecretary.Proofs.Windows.StripChi
public import ProphetSecretary.Proofs.Windows.StripWeightsGrid
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact cell sums for both moments in the kernel bound. At each jump the
step value inside the cell is used for both ends of its trapezoid. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Sharp.Windows.StripDP.Chi
open Strip.WeightsMesh

variable {a : Test} {i j : ℕ} {f H : Fn} {w : ℕ → ℝ}

private theorem sum_cells (hm : 0 < a.m) (hij : i ≤ j) (hj : j ≤ a.m)
    (u : ℕ → ℝ) (P Q : ℕ → ℝ)
    (h : ∀ k < a.m, ∀ z ∈ Ioo (a.t k) (a.t (k+1)),
      f z = P k + (z-a.t k)*(a.m*(Q k-P k)))
    (hu : ∀ k, u k = (P k + Q k)/2) :
    (∫ z in a.t i..a.t j, f z) = (∑ k ∈ Finset.Ico i j, u k)/a.m := by
  have hc (k : ℕ) (hk : k < a.m) :
      IntervalIntegrable f volume (a.t k) (a.t (k+1)) ∧
      (∫ z in a.t k..a.t (k+1), f z) = u k/a.m := by
    have hs : Continuous (fun t => (t-a.t k)*(a.m*(Q k-P k))) :=
      (continuous_id'.sub continuous_const).mul continuous_const
    have ht := (node_mono hm).monotone (Nat.le_succ k)
    have he : EqOn f (fun t => P k + (t-a.t k)*(a.m*(Q k-P k)))
        (Ioo (a.t k) (a.t (k+1))) := fun _ hz => h k hk _ hz
    constructor
    · refine ((intervalIntegrable_const (c:=P k)).add (hs.intervalIntegrable _ _)).congr_uIoo ?_
      rw [uIoo_of_le ht]
      exact he.symm
    rw [intervalIntegral.integral_congr_Ioo_of_le ht he,
      intervalIntegral.integral_add intervalIntegrable_const (hs.intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _) intervalIntegrable_const,
      integral_id,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul,hu]
    have hp : (0:ℝ) < a.m := Nat.cast_pos.mpr hm
    unfold Test.t
    push_cast
    field_simp
    ring
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico (a:=a.t) hij
    (fun k hk => (hc k (hk.2.trans_le hj)).1),Finset.sum_div]
  exact Finset.sum_congr rfl fun k hk => (hc k ((Finset.mem_Ico.mp hk).2.trans_le hj)).2

theorem moments_A (hm : 0 < a.m) (hf : Constant a f w) (hij : i ≤ j) (hj : j ≤ a.m) :
    (moments f H (a.t i) (a.t j)).A = (∑ k ∈ Finset.Ico i j, w k)/a.m := by
  refine sum_cells (f:=f) hm hij hj w w w ?_ (fun _ => by ring)
  intro k hk z hz
  rw [hf k hk _ (Ioo_subset_Ico_self hz)]
  ring

theorem moments_B (hm : 0 < a.m) (hf : Constant a f w) (hh : Affine a H)
    (hij : i ≤ j) (hj : j ≤ a.m) :
    (moments f H (a.t i) (a.t j)).B =
      (∑ k ∈ Finset.Ico i j, w k * (H (a.t k) + H (a.t (k+1)))/2)/a.m := by
  refine sum_cells (f:=fun z => f z * H z) hm hij hj _
    (fun k => w k * H (a.t k)) (fun k => w k * H (a.t (k+1))) ?_ (fun _ => by ring)
  intro k hk z hz
  rw [hf k hk _ (Ioo_subset_Ico_self hz),hh.at_node hm hk (Ioo_subset_Icc_self hz)]
  ring

end Sharp.Windows.StripDP.Chi
