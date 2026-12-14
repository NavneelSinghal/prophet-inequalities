module

public import ProphetSecretary.Proofs.Windows.StripPackedMoment
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-! Shift the moments of the old interval by the new cell's contribution.
The binomial expansion uses integer factors throughout, with the common
denominator y^h left on the opposite side of each inequality. -/
@[expose] public section
namespace Sharp.Windows.StripDP.PackedMoment

open Finset

def coeff (x y h k : ℕ) := (y-x)^k * x^(h-k) * h.choose k

theorem coeff_sum {x y : ℕ} (hxy : x ≤ y) (h : ℕ) :
    ∑ k ∈ range (h+1), coeff x y h k = y^h := by
  unfold coeff
  simpa [Nat.sub_add_cancel hxy] using (add_pow (y-x) x h).symm

private theorem coeff_succ (x y h k : ℕ) :
    coeff x y (h+1) (k+1) =
      coeff x y h (k+1) * x + coeff x y h k * (y-x) := by
  unfold coeff
  rw [Nat.choose_succ_succ', Nat.add_sub_add_right, pow_succ (y-x)]
  by_cases hk : k < h
  · rw [show h-k = h-(k+1)+1 by omega, pow_succ x]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : h < k+1)]
    ring

/-- Every rounded weight is a lower bound for its binomial coefficient
after multiplying by the common denominator. -/
theorem weights_le (x y h k : ℕ) :
    weights x y h k * y^h ≤ 1000000000000 * coeff x y h k := by
  induction h generalizing k with
  | zero =>
    cases k with
    | zero => simp [weights, coeff]
    | succ k => simp [weights]
  | succ h ih =>
    rw [weights, step, pow_succ', ← Nat.mul_assoc]
    refine le_trans (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)) ?_
    cases k with
    | zero =>
      simp only [↓reduceIte, zero_mul, add_zero, coeff, pow_zero, Nat.sub_zero,
        Nat.choose_zero_right, one_mul, mul_one, pow_succ]
      have h0 := ih 0
      simp only [coeff, pow_zero, Nat.sub_zero, Nat.choose_zero_right, one_mul, mul_one] at h0
      rw [mul_right_comm, ← mul_assoc]
      exact Nat.mul_le_mul_right _ h0
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, coeff_succ,
        add_mul, Nat.mul_add]
      rw [mul_right_comm (weights x y h (k+1)), mul_right_comm (weights x y h k),
        ← mul_assoc 1000000000000, ← mul_assoc 1000000000000]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (ih _)) (Nat.mul_le_mul_right _ (ih _))

noncomputable def shifted (x y h : ℕ) (f : ℕ → ℝ) :=
  ∑ k ∈ range (h+1), (coeff x y h k : ℝ) * f (h-k)

theorem shifted_pow (x y h : ℕ) (t : ℝ) :
    shifted x y h (fun j => t^j) = (((y-x : ℕ) : ℝ) + x*t)^h := by
  rw [shifted, add_pow]
  refine sum_congr rfl fun k _ => ?_
  simp only [coeff, Nat.cast_mul, Nat.cast_pow, mul_pow]
  ring

open MeasureTheory in
/-- On the old interval the numerator of the normalized distance changes
from x times D to x times D plus the entire new cell. -/
theorem shifted_integral (x y h : ℕ) (b : ℝ) (H D : ℝ → ℝ)
    (hi : ∀ j ≤ h, IntervalIntegrable (fun z => H z * D z^j) volume 0 b) :
    shifted x y h (fun j => ∫ z in (0:ℝ)..b, H z * D z^j) =
      ∫ z in (0:ℝ)..b, H z * (((y-x : ℕ) : ℝ) + x * D z)^h := by
  let f (k : ℕ) (z : ℝ) := (coeff x y h k : ℝ) * (H z * D z^(h-k))
  have he (z : ℝ) : H z * (((y-x : ℕ) : ℝ) + x * D z)^h =
      ∑ k ∈ range (h+1), f k z := by
    rw [← shifted_pow, shifted, mul_sum]
    exact sum_congr rfl fun k _ => mul_left_comm _ _ _
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (f := f)
    (fun k _ => (hi _ (Nat.sub_le h k)).const_mul _)]
  exact sum_congr rfl fun k _ => (intervalIntegral.integral_const_mul _ _).symm

private theorem lower (x y h : ℕ) (f g : ℕ → ℝ)
    (hn : ∀ j ≤ h, 0 ≤ g j) (hf : ∀ j ≤ h, f j ≤ g j) :
    (∑ k ∈ range (min (h+1) 5), (weights x y h k : ℝ) * f (h-k)) * (y:ℝ)^h ≤
      1000000000000 * shifted x y h g := by
  rw [sum_mul, shifted, mul_sum]
  refine le_trans (sum_le_sum (g := fun k =>
    1000000000000 * ((coeff x y h k : ℝ) * g (h-k))) ?_) ?_
  · intro k _
    rw [mul_right_comm, ← mul_assoc 1000000000000]
    have he : (weights x y h k : ℝ) * (y:ℝ)^h ≤ 1000000000000 * (coeff x y h k : ℝ) := by
      exact_mod_cast weights_le x y h k
    exact (mul_le_mul_of_nonneg_left (hf _ (Nat.sub_le _ _))
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))).trans
      (mul_le_mul_of_nonneg_right he (hn _ (Nat.sub_le _ _)))
  · apply sum_le_sum_of_subset_of_nonneg (range_mono (min_le_left _ _))
    intro k _ _
    exact mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (hn _ (Nat.sub_le _ _)))

def dot (a x y h : ℕ) :=
  ∑ k ∈ range (min (h+1) 5), weights x y h k * spread a (96 * (h-k))

/-- T and Q are the previous normalized moments in units of 10⁻¹².
The tail and the losses from rounding the weights are both charged to
the bound for Q at order zero. -/
theorem shift_bounds (a h : ℕ) {x y : ℕ} (hxy : x ≤ y) (hy : 0 < y)
    (T Q : ℕ → ℝ)
    (ht : ∀ j ≤ h, (read48 a (96*j) : ℝ) ≤ T j)
    (hq : ∀ j ≤ h, Q j ≤ (read48 a (96*j+48) : ℝ))
    (hm : ∀ j ≤ h, Q j ≤ Q 0) :
    let z := dot a x y h
    (low z : ℝ) * (y:ℝ)^h ≤ 1000000000000 * shifted x y h T ∧
    1000000000000 * shifted x y h Q ≤
      ((middle z + (1000000000000 - high z) * read48 a 48 : ℕ) : ℝ) * (y:ℝ)^h := by
  obtain ⟨hl, hm', hw, hw'⟩ := recover_order a h hxy hy
  dsimp only [dot]
  rw [hl, hm', Nat.cast_add, Nat.cast_mul, Nat.cast_sub hw', hw]
  constructor
  · push_cast
    exact lower x y h (fun j => read48 a (96*j)) T
      (fun j hj => (Nat.cast_nonneg _).trans (ht j hj)) ht
  · let c : ℝ := read48 a 48
    have hc : Q 0 ≤ c := by simpa [c] using hq 0 (Nat.zero_le h)
    have hu := lower x y h (fun j => c - read48 a (96*j+48)) (fun j => c - Q j)
      (fun j hj => sub_nonneg.mpr ((hm j hj).trans hc))
      (fun j hj => sub_le_sub_left (hq j hj) c)
    have hs : ∑ k ∈ range (h+1), (coeff x y h k : ℝ) = (y:ℝ)^h := by
      exact_mod_cast coeff_sum hxy h
    simp only [shifted, mul_sub, sum_sub_distrib, ← sum_mul, hs] at hu
    push_cast
    unfold shifted
    unfold c at hu
    linarith only [hu]

end Sharp.Windows.StripDP.PackedMoment
