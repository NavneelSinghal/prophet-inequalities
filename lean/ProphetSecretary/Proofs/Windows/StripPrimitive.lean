module

public import ProphetSecretary.Proofs.Windows.StripPoly
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact integration of the polygon from tools/window_initial.py.
The ordinates are already in real units. At the final knot we integrate
the entire last cell, so no ordinate beyond index 100 is needed. -/

@[expose] public section
open Real MeasureTheory Set
namespace Sharp.Windows.Strip.Exact

def primitive (v : ℕ → ℚ) (x : ℚ) : ℚ :=
  let i := min 99 ⌊100*x⌋₊
  let d := x - (i:ℚ)/100
  ((∑ j ∈ Finset.range i, v j)*2 + v i - v 0)/200 +
    d*(v i+50*d*(v (i+1)-v i))

theorem poly_int (v : ℕ → ℚ) : IntervalIntegrable (poly v) volume 0 1 :=
  (poly_cont v).intervalIntegrable_of_Icc zero_le_one

private theorem poly_part (v : ℕ → ℚ) {i : ℕ} (hi : i < 100)
    {x : ℝ} (hx : x ∈ Icc (grid i) (grid (i+1))) :
    (∫ t in grid i..x, poly v t) =
      (x-grid i)*((v i:ℝ)+50*(x-grid i)*((v (i+1):ℝ)-v i)) := by
  let c := (v (i+1):ℝ)-v i
  have hc : Continuous (fun t => 100*(t-grid i)*c) :=
    (continuous_const.mul (continuous_id'.sub continuous_const)).mul continuous_const
  have he : (∫ t in grid i..x, poly v t) =
      ∫ t in grid i..x, (v i:ℝ)+100*(t-grid i)*c := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le hx.1]
    exact fun _ ht => poly_at v hi ⟨ht.1,ht.2.trans hx.2⟩
  rw [he,intervalIntegral.integral_add intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _) intervalIntegrable_const,
    integral_id,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
  unfold c
  ring

private theorem poly_prefix (v : ℕ → ℚ) {i : ℕ} (hi : i ≤ 100) :
    (∫ t in (0:ℝ)..grid i, poly v t) =
      ((∑ j ∈ Finset.range i, (v j:ℝ))*2 + v i - v 0)/200 := by
  induction i with
  | zero => simp [grid]
  | succ i ih =>
    have h := grid_mono (Nat.le_succ i)
    have h0 := grid_mem (Nat.le_of_succ_le hi)
    have h1 := grid_mem hi
    have hp := poly_part v (i := i) hi (right_mem_Icc.mpr h)
    have hm : IntervalIntegrable (poly v) volume 0 (grid i) :=
      (poly_cont v).mono (Icc_subset_Icc le_rfl h0.2) |>.intervalIntegrable_of_Icc h0.1
    have hn : IntervalIntegrable (poly v) volume (grid i) (grid (i+1)) :=
      (poly_cont v).mono (Icc_subset_Icc h0.1 h1.2) |>.intervalIntegrable_of_Icc h
    rw [← intervalIntegral.integral_add_adjacent_intervals hm hn,ih (Nat.le_of_succ_le hi),
      hp,Finset.sum_range_succ]
    unfold grid
    push_cast
    ring

private theorem poly_cell {x : ℚ} (hx : x ∈ Icc 0 1) :
    let i := min 99 ⌊100*x⌋₊
    (x:ℝ) ∈ Icc (grid i) (grid (i+1)) := by
  let i := min 99 ⌊100*x⌋₊
  have hl : (i:ℚ) ≤ 100*x :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (mul_nonneg (by norm_num) hx.1))
  have hr : 100*x ≤ (i:ℚ)+1 := by
    unfold i
    rcases le_total 99 ⌊100*x⌋₊ with h|h
    · rw [min_eq_left h]
      norm_num
      linarith only [hx.2]
    rw [min_eq_right h]
    exact (Nat.lt_floor_add_one _).le
  change (x:ℝ) ∈ Icc (grid i) (grid (i+1))
  unfold grid
  rw [Nat.cast_succ]
  have hl' := (Rat.cast_le (K := ℝ)).mpr hl
  have hr' := (Rat.cast_le (K := ℝ)).mpr hr
  push_cast at hl' hr'
  constructor <;> linarith only [hl',hr']

theorem primitive_eq (v : ℕ → ℚ) {x : ℚ} (hx : x ∈ Icc 0 1) :
    (primitive v x : ℝ) = ∫ t in (0:ℝ)..(x:ℝ), poly v t := by
  let i := min 99 ⌊100*x⌋₊
  have hi : i < 100 := Nat.lt_succ_of_le (min_le_left _ _)
  have he : (x:ℝ) ∈ Icc (grid i) (grid (i+1)) := poly_cell hx
  have h0 := grid_mem hi.le
  have hm : IntervalIntegrable (poly v) volume 0 (grid i) :=
    (poly_cont v).mono (Icc_subset_Icc le_rfl h0.2) |>.intervalIntegrable_of_Icc h0.1
  have hn : IntervalIntegrable (poly v) volume (grid i) (x:ℝ) :=
    (poly_cont v).mono (Icc_subset_Icc h0.1 (he.2.trans (grid_mem hi).2))
      |>.intervalIntegrable_of_Icc he.1
  rw [← intervalIntegral.integral_add_adjacent_intervals hm hn,poly_prefix v hi.le,
    poly_part v hi he]
  unfold primitive grid i
  push_cast
  rfl

end Sharp.Windows.Strip.Exact
