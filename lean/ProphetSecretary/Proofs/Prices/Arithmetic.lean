module

public import ProphetSecretary.Proofs.Prices.Ranges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Scale and outward rounding for the price exclusion tests. Natural subtraction
implements the positive part. Whenever an unclipped difference is needed,
its order hypothesis is passed explicitly. -/

@[expose] public section
open Real Set
namespace Sharp.Prices.Cert

def S : ℕ := 100000000
def c : ℕ := 72263539
def c₀ : ℕ := 72000000
def Wmax : ℕ := 47796000
def Lmax : ℕ := 65000000
def Vmax : ℕ := 193000000
def Vmin : ℕ := 136060000
def ce (x y : ℕ) := (x+y-1)/y
def dn (x y : ℕ) := x*y/S
def up (x y : ℕ) := ce (x*y) S
def lo (x y : ℕ) := x*S/y
def hi (x y : ℕ) := ce (x*S) y
def p2 (x : ℕ) := dn x x
def m2 (x : ℕ) := up x x
def p3 (x : ℕ) := dn (p2 x) x
def m3 (x : ℕ) := up (m2 x) x
def root (x : ℕ) := Nat.sqrt (S*x)

noncomputable section
def val (x : ℕ) : ℝ := x/(S:ℝ)
variable {x y : ℕ}

theorem S_pos : 0 < (S:ℝ) := by norm_num [S]
theorem S_nat : 0 < S := by decide
theorem nn (x : ℕ) : 0 ≤ val x := by unfold val; positivity
@[simp] theorem val_zero : val 0 = 0 := by simp [val]
@[simp] theorem val_one : val S = 1 := div_self S_pos.ne'
@[simp] theorem val_c : val c = high := by norm_num [val,c,S,high]
@[simp] theorem val_c₀ : val c₀ = 0.72 := by norm_num [val,c₀,S]
@[simp] theorem val_Wmax : val Wmax = 0.47796 := by norm_num [val,Wmax,S]
@[simp] theorem val_Lmax : val Lmax = 0.65 := by norm_num [val,Lmax,S]
@[simp] theorem val_Vmax : val Vmax = 1.93 := by norm_num [val,Vmax,S]
@[simp] theorem val_Vmin : val Vmin = 1.3606 := by norm_num [val,Vmin,S]
@[simp] theorem val_half : val (S/2) = 1/2 := by norm_num [val,S]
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
theorem p2_le (x : ℕ) : val (p2 x) ≤ val x ^ 2 := by rw [sq]; exact dn_le _ _
theorem le_m2 (x : ℕ) : val x ^ 2 ≤ val (m2 x) := by rw [sq]; exact le_up _ _
theorem p3_le (x : ℕ) : val (p3 x) ≤ val x ^ 3 := by
  rw [pow_succ]
  exact (dn_le _ _).trans (mul_le_mul_of_nonneg_right (p2_le _) (nn _))
theorem le_m3 (x : ℕ) : val x ^ 3 ≤ val (m3 x) := by
  rw [pow_succ]
  exact (mul_le_mul_of_nonneg_right (le_m2 _) (nn _)).trans (le_up _ _)
theorem root_le (x : ℕ) : val (root x) ≤ sqrt (val x) := by
  apply Real.le_sqrt_of_sq_le
  have h : (root x:ℝ) * root x ≤ (S:ℝ)*x := by exact_mod_cast Nat.sqrt_le (S*x)
  have := S_pos
  unfold val
  field_simp
  linarith
theorem le_root (x : ℕ) : sqrt (val x) ≤ val (root x+1) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨nn _,?_⟩
  have h : (S:ℝ)*x ≤ ((root x:ℝ)+1)*((root x:ℝ)+1) := by
    exact_mod_cast (Nat.lt_succ_sqrt (S*x)).le
  have := S_pos
  unfold val
  push_cast
  field_simp
  linarith

end
end Sharp.Prices.Cert
