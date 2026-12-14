module

public import ProphetSecretary.Proofs.Witness.Prophet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
open Sharp.IID.Finite

namespace Sharp.PS.Witness

/-- witness.cpp multiplies on the grid, rounding up. The fuel r supplies
the r low digits of k, including any leading zeroes. -/
def ceilMul (x y : ℕ) := (x*y + (S-1)) / S

def power (x k : ℕ) : ℕ → ℕ
  | 0 => S
  | r+1 =>
    let t := power x (k/2) r
    let u := ceilMul t t
    if k%2 = 0 then u else ceilMul x u

def floorTail (j : ℕ) :=
  (y j - level j) * (S - power (S - 407*(m-j)*10000) n 27) / S

def acc (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => acc b k + floorTail (b+k)

theorem Spos : (0:ℝ) < S := by norm_num [S]

theorem ceilMul_le (x y : ℕ) :
    (x:ℝ) / S * (y / (S:ℝ)) ≤ (ceilMul x y : ℝ) / S := by
  have h : x*y ≤ ceilMul x y * S := by
    have := (Nat.div_lt_iff_lt_mul (by decide : 0 < S)).mp
      (show (x*y + (S-1)) / S < ceilMul x y + 1 from Nat.lt_succ_self _)
    rw [Nat.add_mul, one_mul] at this
    have : 0 < S := by decide
    omega
  have : (x:ℝ)*y ≤ (ceilMul x y:ℝ)*S := by exact_mod_cast h
  have := Spos
  field_simp
  rwa [mul_comm (S:ℝ)]

theorem power_le (x k r : ℕ) (hk : k < 2^r) :
    ((x:ℝ)/S)^k ≤ (power x k r:ℝ) / S := by
  induction r generalizing k with
  | zero =>
    have : k = 0 := by simpa using hk
    rw [this, power, pow_zero, div_self Spos.ne']
  | succ r ih =>
    rw [pow_succ] at hk
    have hb := ih (k/2) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hk)
    have hsq := (mul_self_le_mul_self (by positivity) hb).trans (ceilMul_le _ _)
    rw [← sq, ← pow_mul] at hsq
    rw [power]

    split
    · convert hsq using 2
      omega
    · refine le_trans ?_ (ceilMul_le _ _)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hsq (by positivity))
      rw [← pow_succ']
      exact le_of_eq (congrArg (fun l : ℕ => ((x:ℝ)/S)^l) (by omega))

theorem floor_le (j : ℕ) (hj : j < m) : (floorTail j:ℝ) ≤ tail j := by
  let x := S - 407*(m-j)*10000
  let t := power x n 27
  have h : (x:ℝ) / S = 1 - ((m:ℝ)-j)*a := by
    have hu : 407*(m-j)*10000 ≤ S := by unfold m S; omega
    unfold x
    rw [Nat.cast_sub hu]
    push_cast [Nat.cast_sub hj.le]
    norm_num [S,a,D]
    ring
  have hh : (1 - ((m:ℝ)-j)*a)^n ≤ (t:ℝ)/S := by
    rw [← h]
    exact power_le x n 27 (by decide)
  have hy : level j ≤ y j := level_mono.monotone (Nat.le_succ j)
  have h0 : 0 ≤ 1 - (1 - ((m:ℝ)-j)*a)^n := by
    rw [← h]
    have hx : (x:ℝ)/S ≤ 1 := (div_le_one Spos).mpr (Nat.cast_le.mpr (Nat.sub_le _ _))
    exact sub_nonneg.mpr (pow_le_one₀ (by positivity) hx)
  have hb : ((S-t:ℕ):ℝ) ≤ S * (1 - (1 - ((m:ℝ)-j)*a)^n) := by
    rcases le_total t S with ht | ht
    · rw [Nat.cast_sub ht]
      linarith [(le_div_iff₀ Spos).mp hh]
    · rw [Nat.sub_eq_zero_of_le ht, Nat.cast_zero]
      exact mul_nonneg Spos.le h0
  have hq : (floorTail j:ℝ)*S ≤ ((y j-level j:ℕ):ℝ)*((S-t:ℕ):ℝ) := by
    exact_mod_cast Nat.div_mul_le_self ((y j-level j)*(S-t)) S
  rw [Nat.cast_sub hy] at hq
  apply le_of_mul_le_mul_right _ Spos
  refine (hq.trans (mul_le_mul_of_nonneg_left hb (increment _))).trans ?_
  unfold tail
  exact le_of_eq (by ring)

theorem acc_le (b k : ℕ) (hb : b + k ≤ m) :
    (acc b k:ℝ) ≤ ∑ j ∈ Finset.range k, tail (b+j) := by
  induction k with
  | zero => simp [acc]
  | succ k ih =>
    rw [Finset.sum_range_succ, acc, Nat.cast_add]
    exact add_le_add (ih (by omega)) (floor_le _ (by omega))

def blocks : ℕ → ℕ
  | 0 => 0
  | k+1 => blocks k + acc (k*100) 100

theorem blocks_le (k : ℕ) (hk : k*100 ≤ m) :
    (blocks k:ℝ) ≤ ∑ j ∈ Finset.range (k*100), tail j := by
  induction k with
  | zero => simp [blocks]
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, blocks, Nat.cast_add]
    exact add_le_add (ih (by omega)) (acc_le _ _ (by omega))

set_option maxHeartbeats 1000000
theorem batch0 : acc 0 100 = 140493899788196376 := by decide +kernel
theorem batch1 : acc 100 100 = 5843479569266162 := by decide +kernel
theorem batch2 : acc 200 100 = 5386316304915063 := by decide +kernel
theorem batch3 : acc 300 100 = 4874521731836607 := by decide +kernel
theorem batch4 : acc 400 100 = 4305198393508577 := by decide +kernel
theorem batch5 : acc 500 100 = 3675302383288516 := by decide +kernel
theorem batch6 : acc 600 100 = 2981636177431575 := by decide +kernel
theorem batch7 : acc 700 100 = 2220841125003471 := by decide +kernel
theorem batch8 : acc 800 100 = 1389389578705598 := by decide +kernel
theorem batch9 : acc 900 100 = 483576650387128 := by decide +kernel

theorem prophet_num : (1993654161502539073:ℝ) ≤ P μ d n := by
  have hb : blocks 10 = 171654161702539073 := by
    norm_num [blocks, batch0,batch1,batch2,batch3,batch4,batch5,batch6,batch7,batch8,batch9]
  have h : (blocks 10:ℝ) ≤ ∑ j ∈ Finset.range m, tail j :=
    blocks_le 10 (by decide)
  rw [hb] at h
  apply le_trans _ prophet_lower
  norm_num [d] at h ⊢
  linarith

end Sharp.PS.Witness
