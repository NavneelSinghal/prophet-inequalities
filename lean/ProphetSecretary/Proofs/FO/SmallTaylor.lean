module

public import ProphetSecretary.Proofs.FO.SmallCheckDefs
public import ProphetSecretary.Proofs.FO.SmallShape

/-! The integer bounds on exp(−i/N) in free-order.tex:1956–1962.
Differentiating exp(x) times the Taylor polynomial gives the sign of
the remainder on the whole positive half-line. -/
@[expose] public section
noncomputable section
open Real Set

namespace Sharp.FO.Small

def poly : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, x => poly n x + (-x)^(n+1)/(n+1).factorial

lemma poly_zero (n : ℕ) : poly n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [poly,ih]

lemma poly_diff (n : ℕ) (x : ℝ) :
    HasDerivAt (poly n) ((-x)^n/n.factorial-poly n x) x := by
  induction n with
  | zero => simpa [poly] using hasDerivAt_const x (1:ℝ)
  | succ n ih =>
    have hp : (0:ℝ) < n.factorial := by positivity
    convert ih.add ((((hasDerivAt_id' x).neg).pow (n+1)).div_const
      ((n+1).factorial:ℝ)) using 1
    · ext y
      simp only [poly,Pi.add_apply,Pi.pow_apply,Pi.neg_apply]
    · simp only [poly,Pi.neg_apply,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,
        Nat.cast_one,Nat.add_sub_cancel]
      field_simp
      ring

lemma poly_sign (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (-1:ℝ)^n*(poly n x - exp (-x)) := by
  let f := fun y : ℝ => (-1:ℝ)^n*(poly n y * exp y)
  have hd (y : ℝ) : HasDerivAt f (y^n/n.factorial*exp y) y := by
    convert ((poly_diff n y).mul (hasDerivAt_exp y)).const_mul ((-1:ℝ)^n) using 1
    · rw [show (-y)^n = (-1:ℝ)^n*y^n by rw [← mul_pow,neg_one_mul]]
      have hh : (-1:ℝ)^n*(-1:ℝ)^n = 1 := by rw [← mul_pow]; simp
      rw [sub_mul,sub_add_cancel,← mul_assoc,← mul_div_assoc,← mul_assoc,hh,one_mul]
  have hm : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (f' := fun y => y^n/n.factorial*exp y) (fun y _ => (hd y).hasDerivWithinAt) ?_
    intro y hy
    have hh : 0 ≤ y := interior_subset hy
    positivity
  have he := hm (mem_Ici.mpr le_rfl) hx hx
  simp only [f,poly_zero,exp_zero,mul_one] at he
  rw [← mul_nonneg_iff_of_pos_right (exp_pos x), mul_assoc,sub_mul,← exp_add,
    neg_add_cancel,exp_zero]
  linarith

lemma den_pos (k : ℕ) : 0 < (denom k : ℝ) := by
  unfold denom N
  positivity

lemma grid_val (i : ℕ) : grid.x i = (i:ℝ)/N := rfl
lemma grid_nn (i : ℕ) : 0 ≤ grid.x i := by rw [grid_val]; positivity

lemma sign_term (i k : ℕ) :
    ((if k%2 = 0 then i^k else 0 : ℕ):ℝ) -
      ((if k%2 = 1 then i^k else 0 : ℕ):ℝ) = (-(i:ℝ))^k := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · simp [h,(Nat.even_iff.mpr h).neg_pow]
  · simp [h,(Nat.odd_iff.mpr h).neg_pow]

lemma terms_eq (i n : ℕ) :
    (terms i 0 n:ℝ) - terms i 1 n = poly n (grid.x i) * denom n := by
  induction n with
  | zero => norm_num [terms,poly,denom]
  | succ n ih =>
    rw [terms,terms,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
      add_sub_add_comm,← sub_mul,ih,sign_term]
    have hn : (0:ℝ) < N := by norm_num [N]
    have hf : (0:ℝ) < n.factorial := by positivity
    rw [poly,grid_val]
    simp only [denom,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,
      ← neg_div,div_pow]
    field_simp
    ring

lemma ceilDiv_bound (a b : ℕ) (hb : 0 < b) : (a:ℝ) ≤ (ceilDiv a b:ℝ)*b := by
  suffices a ≤ ceilDiv a b*b by exact_mod_cast this
  unfold ceilDiv
  have := Nat.lt_div_mul_add (a := a+b-1) hb
  omega

lemma taylor_low (i n : ℕ) (hn : Odd n) :
    ((S * (terms i 0 n - terms i 1 n) / denom n : ℕ):ℝ) ≤ S*exp (-(grid.x i)) := by
  have h := poly_sign n (grid_nn i)
  rw [hn.neg_pow,one_pow] at h
  rcases le_total (terms i 1 n) (terms i 0 n) with he | he
  · apply (mul_le_mul_iff_left₀ (den_pos n)).mp
    have hd := Nat.div_mul_le_self (S * (terms i 0 n - terms i 1 n)) (denom n)
    have hd' := (Nat.cast_le (α := ℝ)).mpr hd
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub he,terms_eq] at hd'
    exact hd'.trans (by rw [← mul_assoc]; gcongr; linarith)
  · rw [Nat.sub_eq_zero_of_le he,mul_zero,Nat.zero_div,Nat.cast_zero]
    positivity

lemma taylor_high (i n : ℕ) (hn : Even n) :
    S*exp (-(grid.x i)) ≤ (ceilDiv (S * (terms i 0 n - terms i 1 n)) (denom n):ℝ) := by
  have h := poly_sign n (grid_nn i)
  rw [hn.neg_pow,one_pow] at h
  have he : terms i 1 n ≤ terms i 0 n := by
    rw [← Nat.cast_le (α := ℝ), ← sub_nonneg,terms_eq]
    exact mul_nonneg (by linarith [exp_pos (-(grid.x i))]) (den_pos n).le
  apply (mul_le_mul_iff_left₀ (den_pos n)).mp
  have hh : 0 < denom n := by exact_mod_cast den_pos n
  refine le_trans ?_ (ceilDiv_bound _ _ hh)
  rw [Nat.cast_mul,Nat.cast_sub he,terms_eq,← mul_assoc]
  gcongr
  linarith

theorem exp_bounds (i : ℕ) :
    (expLo i:ℝ) ≤ S*exp (-(grid.x i)) ∧ S*exp (-(grid.x i)) ≤ expHi i :=
  ⟨taylor_low i 79 (by decide),taylor_high i 80 (by decide)⟩

end Sharp.FO.Small
