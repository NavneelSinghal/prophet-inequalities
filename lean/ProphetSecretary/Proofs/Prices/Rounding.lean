module

public import ProphetSecretary.Proofs.Prices.Arithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
open Real Set
namespace Sharp.Prices.Cert

/-! Combining inequalities with the elementary operations. -/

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

theorem m2_of (h : x ≤ val a) (hx : 0 ≤ x) : x^2 ≤ val (m2 a) :=
  (pow_le_pow_left₀ hx h 2).trans (le_m2 a)
theorem p2_of (h : val a ≤ x) : val (p2 a) ≤ x^2 :=
  (p2_le a).trans (pow_le_pow_left₀ (nn _) h 2)
theorem m3_of (h : x ≤ val a) (hx : 0 ≤ x) : x^3 ≤ val (m3 a) :=
  (pow_le_pow_left₀ hx h 3).trans (le_m3 a)

theorem sub_up (hx : x ≤ val a) (hy : val b ≤ y) : x-y ≤ val (a-b) :=
  (sub_le_sub hx hy).trans (val_sub_le _ _)
theorem sub_dn (hx : val a ≤ x) (hy : y ≤ val b) (hz : 0 ≤ x-y) : val (a-b) ≤ x-y := by
  rw [val_sub_pos]
  exact max_le (sub_le_sub hx hy) hz
theorem pos_up (hx : x ≤ val a) (hy : val b ≤ y) : pos (x-y) ≤ val (a-b) := by
  rw [val_sub_pos]
  exact max_le_max (sub_le_sub hx hy) le_rfl
theorem pos_dn (hx : val a ≤ x) (hy : y ≤ val b) : val (a-b) ≤ pos (x-y) := by
  rw [val_sub_pos]
  exact max_le_max (sub_le_sub hx hy) le_rfl
theorem add_dn (hx : val a ≤ x) (hy : val b ≤ y) : val (a+b) ≤ x+y :=
  (val_add a b).le.trans (add_le_add hx hy)
theorem add_up (hx : x ≤ val a) (hy : y ≤ val b) : x+y ≤ val (a+b) :=
  (add_le_add hx hy).trans (val_add a b).ge

theorem ce_of (d : ℕ) (hx : x ≤ val a) : x/d ≤ val (ce a d) :=
  (div_le_div_of_nonneg_right hx (Nat.cast_nonneg _)).trans (le_ce _ _)
theorem fl_of (d : ℕ) (hx : val a ≤ x) : val (a/d) ≤ x/d :=
  (floor_le _ _).trans (div_le_div_of_nonneg_right hx (Nat.cast_nonneg _))

theorem ce2 (hx : x ≤ val a) : x/2 ≤ val (ce a 2) := by simpa using ce_of 2 hx
theorem fl2 (hx : val a ≤ x) : val (a/2) ≤ x/2 := by simpa using fl_of 2 hx
theorem ce3 (hx : x ≤ val a) : x/3 ≤ val (ce a 3) := by simpa using ce_of 3 hx
theorem fl3 (hx : val a ≤ x) : val (a/3) ≤ x/3 := by simpa using fl_of 3 hx
theorem ce4 (hx : x ≤ val a) : x/4 ≤ val (ce a 4) := by simpa using ce_of 4 hx
theorem fl6 (hx : val a ≤ x) : val (a/6) ≤ x/6 := by simpa using fl_of 6 hx
theorem twice (a : ℕ) : val (2*a) = 2*val a := by rw [val_mul']; norm_num
theorem double_up (hx : x ≤ val a) : 2*x ≤ val (2*a) := by rw [twice]; gcongr
theorem double_dn (hx : val a ≤ x) : val (2*a) ≤ 2*x := by rw [twice]; gcongr

end Sharp.Prices.Cert
