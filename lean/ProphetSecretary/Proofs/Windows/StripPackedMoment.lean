module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Each normalized moment occupies 48 bits. A weighted sum of pairs
uses 96 bits for each coordinate, followed by the total weight. -/
@[expose] public section
namespace Sharp.Windows.StripDP.PackedMoment

def read48 (a i : ℕ) := Nat.land (Nat.shiftRight a i) 281474976710655

def spread (a i : ℕ) :=
  Nat.add 6277101735386680763835789423207666416102355444464034512896
    (Nat.add (read48 a i) (Nat.shiftLeft (read48 a (Nat.add i 48)) 96))

def low (z : ℕ) := Nat.land z 79228162514264337593543950335
def middle (z : ℕ) := low (Nat.shiftRight z 96)
def high (z : ℕ) := Nat.shiftRight z 192

theorem read48_lt (a i : ℕ) : read48 a i < 2^48 := by
  change ((a >>> i) &&& (2^48 - 1)) < 2^48
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem spread_eq (a i : ℕ) :
    spread a i = read48 a i + (read48 a (i+48) + 2^96) * 2^96 := by
  change 2^96 * 2^96 + (read48 a i + (read48 a (i+48) <<< 96)) = _
  rw [Nat.shiftLeft_eq, Nat.add_mul, Nat.add_comm (2^96 * 2^96), Nat.add_assoc]

private theorem split {t q : ℕ} (w : ℕ) (ht : t < 2^96) (hq : q < 2^96) :
    let z := t + (q + w * 2^96) * 2^96
    low z = t ∧ middle z = q ∧ high z = w := by
  have hd : (t + (q + w * 2^96) * 2^96) / 2^96 = q + w * 2^96 := by
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ht, Nat.zero_add]
  have hm (x : ℕ) : low x = x % 2^96 := Nat.and_two_pow_sub_one_eq_mod x 96
  dsimp only [middle, high]
  refine ⟨?_, ?_, ?_⟩
  · rw [hm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  · rw [hm, Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow, hd,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
  · rw [Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow, show 2^192 = (2:ℕ)^96 * 2^96 by rfl,
      ← Nat.div_div_eq_div_mul, hd, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hq, Nat.zero_add]

/-- The shift and mask operations in the packed checker give exactly the two
scalar dot products and the weight used to compute the residual mass. -/
theorem recover (s : Finset ℕ) (a : ℕ) (w offset : ℕ → ℕ)
    (hw : ∑ k ∈ s, w k ≤ 1000000000000) :
    let z := ∑ k ∈ s, w k * spread a (offset k)
    low z = ∑ k ∈ s, w k * read48 a (offset k) ∧
    middle z = ∑ k ∈ s, w k * read48 a (offset k + 48) ∧
    high z = ∑ k ∈ s, w k := by
  have bound (g : ℕ → ℕ) : ∑ k ∈ s, w k * read48 a (g k) < 2^96 := by
    calc
      _ ≤ ∑ k ∈ s, w k * 2^48 :=
        Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ (read48_lt a (g k)).le
      _ = (∑ k ∈ s, w k) * 2^48 := (Finset.sum_mul ..).symm
      _ ≤ 1000000000000 * 2^48 := Nat.mul_le_mul_right _ hw
      _ < 2^96 := by decide
  have term (k : ℕ) : w k * spread a (offset k) =
      w k * read48 a (offset k) + (w k * read48 a (offset k+48) + w k * 2^96) * 2^96 := by
    rw [spread_eq, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_add]
  dsimp only
  simp only [term, Finset.sum_add_distrib, ← Finset.sum_mul]
  exact split _ (bound offset) (bound fun k => offset k + 48)

/-- The recurrence rounds down and discards all indices beyond the cut. -/
def step (x y : ℕ) (w : ℕ → ℕ) (k : ℕ) :=
  (w k * x + (if k = 0 then 0 else w (k-1)) * (y-x)) / y

theorem step_sum (n : ℕ) {x y : ℕ} (hxy : x ≤ y) (hy : 0 < y) (w : ℕ → ℕ) :
    ∑ k ∈ Finset.range n, step x y w k ≤ ∑ k ∈ Finset.range n, w k := by
  have prev : (∑ k ∈ Finset.range n, if k = 0 then 0 else w (k-1)) ≤
      ∑ k ∈ Finset.range n, w k := by
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ w]
      simp
  apply Nat.le_of_mul_le_mul_right _ hy
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ k ∈ Finset.range n, (w k * x + (if k = 0 then 0 else w (k-1)) * (y-x)) :=
      Finset.sum_le_sum fun k _ => Nat.div_mul_le_self _ _
    _ ≤ (∑ k ∈ Finset.range n, w k) * x + (∑ k ∈ Finset.range n, w k) * (y-x) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ prev) _
    _ = _ := by rw [← Nat.mul_add, Nat.add_sub_of_le hxy]

def weights (x y : ℕ) : ℕ → ℕ → ℕ
  | 0 => fun k => if k = 0 then 1000000000000 else 0
  | h+1 => step x y (weights x y h)

theorem weights_sum (n h : ℕ) {x y : ℕ} (hxy : x ≤ y) (hy : 0 < y) :
    ∑ k ∈ Finset.range n, weights x y h k ≤ 1000000000000 := by
  induction h with
  | zero =>
    cases n with
    | zero => simp
    | succ n => simp [weights]
  | succ h ih => exact (step_sum n hxy hy (weights x y h)).trans ih

/-- At order h the checker uses only the first five available predecessors.
The adjacent fields of each predecessor are T and Q, in that order. -/
theorem recover_order (a h : ℕ) {x y : ℕ} (hxy : x ≤ y) (hy : 0 < y) :
    let s := Finset.range (min (h+1) 5)
    let w := weights x y h
    let z := ∑ k ∈ s, w k * spread a (96 * (h-k))
    low z = ∑ k ∈ s, w k * read48 a (96 * (h-k)) ∧
    middle z = ∑ k ∈ s, w k * read48 a (96 * (h-k) + 48) ∧
    high z = ∑ k ∈ s, w k ∧ high z ≤ 1000000000000 := by
  have hw := weights_sum (min (h+1) 5) h hxy hy
  obtain ⟨ht,hq,hw'⟩ := recover _ a _ (fun k => 96 * (h-k)) hw
  exact ⟨ht,hq,hw',hw'.le.trans hw⟩

end Sharp.Windows.StripDP.PackedMoment
