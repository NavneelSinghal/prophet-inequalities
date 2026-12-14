module

public import ProphetSecretary.Companion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Nonnegative fixed point bounds for the common admission schedule.
The scale leaves room for accumulating thousands of quadrature errors.
As in Prices.Arithmetic, subtraction on the lower side requires a proof
that the real difference is nonnegative. -/
@[expose] public section
open Real Set
namespace Sharp.IID.Common.FP

def S : ℕ := 10^18
def ce (x y : ℕ) := (x+y-1)/y
def dn (x y : ℕ) := x*y/S
def up (x y : ℕ) := ce (x*y) S
def lo (x y : ℕ) := x*S/y
def hi (x y : ℕ) := ce (x*S) y

noncomputable section
def val (x : ℕ) : ℝ := x/(S:ℝ)
variable {x y : ℕ}

theorem S_pos : 0 < (S:ℝ) := by norm_num [S]
theorem S_nat : 0 < S := by decide
theorem nn (x : ℕ) : 0 ≤ val x := by unfold val; positivity
@[simp] theorem val_zero : val 0 = 0 := by simp [val]
@[simp] theorem val_one : val S = 1 := div_self S_pos.ne'
@[simp] theorem val_le : val x ≤ val y ↔ x ≤ y := by
  simp [val, div_le_div_iff_of_pos_right S_pos]
@[simp] theorem val_lt : val x < val y ↔ x < y := by
  simp [val, div_lt_div_iff_of_pos_right S_pos]
@[simp] theorem val_pos : 0 < val x ↔ 0 < x := by
  simpa only [val_zero] using val_lt (x := 0) (y := x)
@[simp] theorem val_add (x y : ℕ) : val (x+y) = val x + val y := by simp [val,add_div]
@[simp] theorem val_min (x y : ℕ) : val (min x y) = min (val x) (val y) :=
  (show Monotone val from fun _ _ h => val_le.mpr h).map_min
@[simp] theorem val_max (x y : ℕ) : val (max x y) = max (val x) (val y) :=
  (show Monotone val from fun _ _ h => val_le.mpr h).map_max
theorem val_sub (h : y ≤ x) : val (x-y) = val x - val y := by
  simp [val,Nat.cast_sub h,sub_div]
theorem val_sub_pos (x y : ℕ) : val (x-y) = pos (val x-val y) := by
  rcases le_total x y with h | h
  · rw [Nat.sub_eq_zero_of_le h,val_zero]
    exact (max_eq_right (sub_nonpos.mpr (val_le.mpr h))).symm
  rw [val_sub h]
  exact (max_eq_left (sub_nonneg.mpr (val_le.mpr h))).symm
theorem val_sub_le (x y : ℕ) : val x-val y ≤ val (x-y) := by
  rw [val_sub_pos]
  exact le_max_left _ _
theorem val_mul (x y : ℕ) : val (x*y) = val x * y := by
  simp [val,div_mul_eq_mul_div]
theorem val_mul' (x y : ℕ) : val (x*y) = (x:ℝ) * val y := by
  rw [mul_comm,val_mul,mul_comm]

theorem floor_cast (x y : ℕ) : ((x/y:ℕ):ℝ) ≤ (x:ℝ)/y := by
  rcases y.eq_zero_or_pos with h | h
  · simp [h]
  exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self x y)
theorem ceil_cast (x y : ℕ) : (x:ℝ)/y ≤ ((ce x y:ℕ):ℝ) := by
  rcases y.eq_zero_or_pos with h | h
  · simp [h,ce]
  have h₁ := Nat.lt_mul_div_succ (x+y-1) h
  rw [Nat.mul_add,mul_one,mul_comm y] at h₁
  rw [div_le_iff₀ (by positivity)]
  have he : x ≤ ce x y * y := by unfold ce; omega
  exact_mod_cast he
theorem floor_le (x y : ℕ) : val (x/y) ≤ val x / y := by
  unfold val
  rw [div_right_comm (x:ℝ)]
  exact div_le_div_of_nonneg_right (floor_cast x y) S_pos.le
theorem le_ce (x y : ℕ) : val x / y ≤ val (ce x y) := by
  unfold val
  rw [div_right_comm (x:ℝ)]
  exact div_le_div_of_nonneg_right (ceil_cast x y) S_pos.le
theorem dn_le (x y : ℕ) : val (dn x y) ≤ val x * val y := by
  apply (floor_le (x*y) S).trans
  rw [val_mul, mul_div_assoc]
  exact le_rfl
theorem le_up (x y : ℕ) : val x * val y ≤ val (up x y) := by
  refine le_trans ?_ (le_ce (x*y) S)
  rw [val_mul,mul_div_assoc]
  exact le_rfl
theorem lo_le (x y : ℕ) : val (lo x y) ≤ val x / val y := by
  refine (floor_le (x*S) y).trans ?_
  rw [val_mul,show val y = y/(S:ℝ) from rfl, div_div_eq_mul_div]
theorem le_hi (x y : ℕ) : val x / val y ≤ val (hi x y) := by
  refine le_trans ?_ (le_ce (x*S) y)
  rw [val_mul,show val y = y/(S:ℝ) from rfl, div_div_eq_mul_div]

variable {a b d : ℕ} {x y : ℝ}

theorem dn_of (hx : val a ≤ x) (hy : val b ≤ y) : val (dn a b) ≤ x*y :=
  (dn_le a b).trans (mul_le_mul hx hy (nn b) ((nn a).trans hx))

theorem up_of (hx : x ≤ val a) (hy : y ≤ val b) (hy' : 0 ≤ y) : x*y ≤ val (up a b) :=
  (mul_le_mul hx hy hy' (nn a)).trans (le_up a b)

theorem up_nn (hx : x ≤ val a) (hy : y ≤ val b) (hx' : 0 ≤ x) : x*y ≤ val (up a b) := by
  rw [mul_comm]
  exact (mul_le_mul hy hx hx' (nn b)).trans (by rw [mul_comm]; exact le_up _ _)

theorem hi_of (hx : x ≤ val a) (hy : val b ≤ y) (hb : 0 < val b) :
    x/y ≤ val (hi a b) :=
  (div_le_div₀ (nn _) hx hb hy).trans (le_hi a b)

theorem lo_of (hx : val a ≤ x) (hy : y ≤ val b) (hb : 0 < y) :
    val (lo a b) ≤ x/y :=
  (lo_le a b).trans (div_le_div₀ ((nn _).trans hx) hx hb hy)


theorem sub_up (hx : x ≤ val a) (hy : val b ≤ y) : x-y ≤ val (a-b) :=
  (sub_le_sub hx hy).trans (val_sub_le _ _)
theorem sub_dn (hx : val a ≤ x) (hy : y ≤ val b) (hz : 0 ≤ x-y) : val (a-b) ≤ x-y := by
  rw [val_sub_pos]
  exact max_le (sub_le_sub hx hy) hz

end
end Sharp.IID.Common.FP
