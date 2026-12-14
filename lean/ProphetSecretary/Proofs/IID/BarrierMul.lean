module

public import ProphetSecretary.Proofs.IID.Barrier
import Mathlib.Tactic.Ring

/-! Polynomial arithmetic with upward and downward rounding. Clipping
the tail is sound throughout the normalized time interval. -/

@[expose] public section
open Set
namespace Sharp.IID.Upper.Barrier

private theorem top_raw (p : Coeffs) {x : ℝ} (hx : x ∈ Icc 0 1) :
    val p x ≤ (top p : ℝ) := by
  induction p with
  | nil => simp [val,top]
  | cons a p ih =>
    rw [val,top,Int.cast_add,Int.cast_max,Int.cast_zero]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (ih.trans (le_max_right _ _)) hx.1).trans
      (mul_le_of_le_one_left (le_max_left _ _) hx.2))

theorem top_le (p : Coeffs) {x : ℝ} (hx : x ∈ Icc 0 1) :
    readP p x ≤ num (top p) :=
  div_le_div_of_nonneg_right (top_raw p hx) posD.le

private theorem clip_raw (n : ℕ) (p : Coeffs) {x : ℝ} (hx : x ∈ Icc 0 1) :
    val p x ≤ val (clip n p) x := by
  induction n generalizing p with
  | zero => simpa [clip,val] using top_raw p hx
  | succ n ih =>
    cases p with
    | nil => exact le_rfl
    | cons a p =>
      rw [clip,val,val]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih p) hx.1)

private theorem round_coeff (a : ℤ) :
    num a ≤ ((-((-a)/(D:ℤ)) : ℤ) : ℝ) := by
  have hd : (D : ℤ) ≠ 0 := by exact_mod_cast (Nat.cast_pos.mp posD).ne'
  apply (div_le_iff₀ posD).mpr
  have h : a ≤ -((-a)/(D:ℤ)) * D := by
    rw [neg_mul,le_neg]
    exact Int.ediv_mul_le _ hd
  exact_mod_cast h

private theorem round_poly (p : Coeffs) {x : ℝ} (hx : 0 ≤ x) :
    readP p x ≤ val (roundUp p) x := by
  induction p with
  | nil => simp [readP,val,roundUp]
  | cons a p ih =>
    rw [show roundUp (a::p) = (-((-a)/(D:ℤ)))::roundUp p from rfl,readP,val,val,
      add_div,mul_div_assoc]
    exact add_le_add (round_coeff a) (mul_le_mul_of_nonneg_left ih hx)

private theorem product_bound (p q r : Coeffs) {x : ℝ} (hx : 0 ≤ x)
    (hr : val (times p q) x ≤ val r x) :
    readP p x * readP q x ≤ readP (roundUp r) x := by
  have he : readP p x * readP q x = readP (times p q) x / D := by
    rw [readP,readP,readP,val_times,div_mul_div_comm,div_mul_eq_div_div]
  rw [he]
  exact div_le_div_of_nonneg_right
    ((div_le_div_of_nonneg_right hr posD.le).trans (round_poly r hx)) posD.le

theorem prod_le (p q : Coeffs) {x : ℝ} (hx : x ∈ Icc 0 1) :
    readP p x * readP q x ≤ readP (prod p q) x :=
  product_bound p q _ hx.1 le_rfl

theorem mulUp_le (p q : Coeffs) {x : ℝ} (hx : x ∈ Icc 0 1) :
    readP p x * readP q x ≤ readP (mulUp p q) x :=
  product_bound p q _ hx.1 (clip_raw 18 _ hx)

private theorem read_neg (p : Coeffs) (x : ℝ) :
    readP (scale (-1) p) x = -readP p x := by
  simp [readP,val_scale,neg_div]

theorem mulDown_le (p q : Coeffs) {x : ℝ} (hx : x ∈ Icc 0 1) :
    readP (mulDown p q) x ≤ readP p x * readP q x := by
  have hu := mulUp_le p (scale (-1) q) hx
  rw [read_neg,mul_neg] at hu
  rw [mulDown,read_neg]
  exact neg_le.mp hu

private theorem read_cons (a : ℤ) (p : Coeffs) (x : ℝ) :
    readP (a::p) x = num a + x * readP p x := by
  rw [readP,val,add_div,mul_div_assoc]
  rfl

private theorem read_add (a : ℤ) (p : Coeffs) (x : ℝ) :
    readP (plus [a] p) x = num a + readP p x := by
  simp [readP,val_plus,val,num,add_div]

theorem composeUp_le (z p : Coeffs) {x : ℝ} (hx : x ∈ Icc 0 1) (hz : 0 ≤ readP z x) :
    readP p (readP z x) ≤ readP (composeUp z p) x := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    cases p with
    | nil => simp [composeUp,readP,val]
    | cons b p =>
      rw [composeUp,read_add,read_cons]
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left ih hz).trans (mulUp_le _ _ hx))

theorem composeDown_le (z p : Coeffs) {x : ℝ} (hx : x ∈ Icc 0 1) (hz : 0 ≤ readP z x) :
    readP (composeDown z p) x ≤ readP p (readP z x) := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    cases p with
    | nil => simp [composeDown,readP,val]
    | cons b p =>
      rw [composeDown,read_add,read_cons]
      exact add_le_add le_rfl ((mulDown_le _ _ hx).trans (mul_le_mul_of_nonneg_left ih hz))

end Sharp.IID.Upper.Barrier
