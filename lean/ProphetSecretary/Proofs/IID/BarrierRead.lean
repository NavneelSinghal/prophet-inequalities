module

public import ProphetSecretary.Proofs.IID.BarrierData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace Sharp.IID.Upper.Barrier

@[simp] theorem num_zero : num 0 = 0 := by simp [num]
@[simp] theorem num_add (a b : ℤ) : num (a+b) = num a + num b := by simp [num,add_div]
@[simp] theorem num_le {a b : ℤ} : num a ≤ num b ↔ a ≤ b := by
  simp [num,div_le_div_iff_of_pos_right posD]
@[simp] theorem num_neg (a : ℤ) : num (-a) = -num a := by simp [num,neg_div]
@[simp] theorem num_max (a b : ℤ) : num (max a b) = max (num a) (num b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h,max_eq_right (num_le.mpr h)]
  · rw [max_eq_left h,max_eq_left (num_le.mpr h)]
@[simp] theorem num_D : num D = 1 := by simp [num,posD.ne']

@[simp] theorem readP_singleton (a : ℤ) (x : ℝ) : readP [a] x = num a := by
  simp [readP,val,num]
@[simp] theorem readP_plus (p q : Coeffs) (x : ℝ) :
    readP (plus p q) x = readP p x + readP q x := by simp [readP,val_plus,add_div]
@[simp] theorem readP_neg (p : Coeffs) (x : ℝ) :
    readP (scale (-1) p) x = -readP p x := by simp [readP,val_scale,neg_div]
@[simp] theorem readP_subP (p q : Coeffs) (x : ℝ) :
    readP (subP p q) x = readP p x - readP q x := by simp [subP,sub_eq_add_neg]
@[simp] theorem readP_oneP (x : ℝ) : readP oneP x = 1 := by simp [oneP]
theorem num_eval (p : Coeffs) (a : ℤ) : num (evalZ p a) = readP p a := by
  rw [num,readP,val_Z]

private theorem ratio (a b c e : ℝ) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) :
    a*c*e / (b*c*e) = a/b := by field_simp
private theorem ratio2 (a b c e f : ℝ) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) (hf : 0 < f) :
    a*c*e*f / (b*c*e*f) = a/b ∧
    c*e*f*a / (b*c*e*f) = a/b ∧
    c*f*a / (b*c*e*f) = a/(e*b) := by
  constructor
  · field_simp
  constructor <;> field_simp
private theorem exp_pos : 0 < ((10^31 : ℕ):ℝ) := Nat.cast_pos.mpr (by decide)

private theorem len_aux (a b c e : ℕ) (hb : 0 < (b:ℝ)) (hc : 0 < (c:ℝ)) (he : 0 < (e:ℝ)) :
    (((a*c*e:ℕ):ℤ):ℝ) / (↑(b*c*e:ℕ) : ℝ) = (a:ℝ)/b := by
  simp only [Int.cast_natCast]
  simp only [Nat.cast_mul]
  exact ratio _ _ _ _ hb hc he

private theorem scale_aux (a b c e f : ℕ) (x : ℝ) (hb : 0 < (b:ℝ)) (hc : 0 < (c:ℝ))
    (he : 0 < (e:ℝ)) (hf : 0 < (f:ℝ)) :
    (((a*c*e*f:ℕ):ℤ):ℝ) / (↑(b*c*e*f:ℕ) : ℝ) = (a:ℝ)/b ∧
    (((c*e*f:ℕ):ℤ):ℝ)*x / (↑(b*c*e*f:ℕ) : ℝ) = x/b ∧
    (((c*f:ℕ):ℤ):ℝ)*x / (↑(b*c*e*f:ℕ) : ℝ) = x/((e:ℝ)*b) := by
  simp only [Int.cast_natCast]
  simp only [Nat.cast_mul]
  exact ⟨(ratio2 a _ _ _ _ hb hc he hf).1,(ratio2 x _ _ _ _ hb hc he hf).2⟩

theorem num_lenZ (l r : ℕ) : num (lenZ l r) = mass l r :=
  len_aux (len l r) B M (10^31) B_pos M_pos exp_pos
theorem num_sure : num sure = stream.d :=
  (scale_aux anchor base size M (10^31) 0 base_pos size_pos M_pos exp_pos).1
theorem readP_mark (f : Coeffs) (x : ℝ) : readP (mark f) x = piece f x := by
  rw [readP,mark,val_scale]
  exact (scale_aux 0 base size M (10^31) (val f x) base_pos size_pos M_pos exp_pos).2.1
theorem readP_area (f : Coeffs) (x : ℝ) :
    readP (area f) x = val (primitive f) x / ((M:ℝ)*base) := by
  rw [readP,area,val_scale]
  exact (scale_aux 0 base size M (10^31) (val (primitive f) x) base_pos size_pos M_pos exp_pos).2.2

end Sharp.IID.Upper.Barrier
