module

public import ProphetSecretary.Proofs.IID.UpperData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
open Real Set MeasureTheory

namespace Sharp.IID.Upper

/-- In a moment of order ≤ 45 of the degree-22 polynomial, the largest
denominator from integrating a monomial is 68. -/
def M : ℕ := Nat.factorial 68
def moment : Coeffs → ℕ → ℤ
  | [], _ => 0
  | c::f, j => c * (↑(M / (j+1)) : ℤ) + moment f (j+1)

theorem moment_spec (f : Coeffs) (j : ℕ) (hj : j + f.length ≤ 68) :
    (moment f j:ℝ) = M * ∫ z in (0:ℝ)..1, z^j * val f z := by
  induction f generalizing j with
  | nil => simp [moment,val]
  | cons c f ih =>
    rw [List.length_cons] at hj
    have he (z : ℝ) : z^j * val (c::f) z = z^j * c + z^(j+1) * val f z := by
      rw [val,pow_succ]; ring
    simp_rw [he]
    rw [intervalIntegral.integral_add (f:=fun z : ℝ => z^j*c) (g:=fun z => z^(j+1)*val f z)
      (((continuous_id.pow j).mul continuous_const).intervalIntegrable _ _)
      (((continuous_id.pow (j+1)).mul (val_cont _)).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, integral_pow, one_pow, zero_pow (by omega : j+1 ≠ 0),
      moment, Int.cast_add, ih _ (by omega), Int.cast_mul, Int.cast_natCast,
      Nat.cast_div_charZero (show j+1 ∣ M from Nat.dvd_factorial (by omega) (by omega)),
      Nat.cast_add, Nat.cast_one]
    ring

/-- Taylor numerator with common denominator B^46 * 46!. -/
def B := base * size
def T := B^46 * Nat.factorial 46
def coeff (x j : ℕ) : ℕ := x^j * B^(46-j) * (Nat.factorial 46 / Nat.factorial j)

def terms (x : ℕ) (w : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => terms x w n + (coeff x n:ℤ)*w n

theorem B_pos : 0 < (B:ℝ) := by norm_num [B,base,size]
theorem T_pos : 0 < (T:ℝ) := by
  have := B_pos
  unfold T
  push_cast
  positivity
theorem M_pos : 0 < (M:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)

theorem coeff_spec (x j : ℕ) (hj : j ≤ 46) :
    (coeff x j:ℝ) = T * (((x:ℝ)/B)^j / j.factorial) := by
  unfold coeff T
  push_cast [Nat.cast_div_charZero (Nat.factorial_dvd_factorial hj)]
  rw [pow_sub₀ (B:ℝ) B_pos.ne' hj, div_pow]
  ring

theorem terms_spec (x : ℕ) (w : ℕ → ℤ) (n : ℕ) (hn : n ≤ 46) :
    (terms x w n:ℝ) = T * ∑ j ∈ Finset.range n, ((x:ℝ)/B)^j / j.factorial * (w j:ℝ) := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    rw [terms, Int.cast_add, Int.cast_mul, Int.cast_natCast, ih (by omega),
      coeff_spec _ _ (by omega), Finset.sum_range_succ]
    ring

def expNum (x : ℕ) := terms x (fun _ => 1) 46 + 2*(x:ℤ)^46
def R : ℕ := 10^46

theorem R_pos : 0 < (R:ℝ) := by norm_num [R]

/-- At the left endpoint of each piece bound exp(-x) from below by
reciprocating a degree-45 sum plus twice the first omitted term. -/
theorem exp_spec (x : ℕ) (hx : x ≤ B) :
    T * Real.exp ((x:ℝ)/B) ≤ (expNum x:ℝ) := by
  have hu : (x:ℝ)/B ≤ 1 := (div_le_one B_pos).mpr (Nat.cast_le.mpr hx)
  have he := Real.exp_bound' (by positivity) hu (by decide : 0 < 46)
  refine (mul_le_mul_of_nonneg_left he T_pos.le).trans ?_
  rw [expNum, Int.cast_add, terms_spec _ _ _ le_rfl, mul_add]
  simp only [Int.cast_one, mul_one]
  refine add_le_add le_rfl ?_
  unfold T
  push_cast
  have := B_pos
  field_simp
  nlinarith [show (0:ℝ) ≤ (x:ℝ)^46 by positivity]

theorem exp_lower {x L : ℕ} (hx : x ≤ B)
    (h : (L:ℤ)*expNum x ≤ (R:ℤ)*T) :
    (L:ℝ)/R ≤ Real.exp (-((x:ℝ)/B)) := by
  have hh : (L:ℝ)*expNum x ≤ (R:ℝ)*T := by exact_mod_cast h
  have he := mul_le_mul_of_nonneg_left (exp_spec x hx) (show (0:ℝ) ≤ L by positivity)
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  apply le_of_mul_le_mul_left _ T_pos
  have := R_pos
  field_simp
  nlinarith

noncomputable def weighted (x : ℕ) (f : Coeffs) :=
  ∫ z in (0:ℝ)..1, Real.exp (((x:ℝ)/B)*z) * piece f z

theorem moment_lower {x L : ℕ} {f : Coeffs} (hf : f.length ≤ 23)
    (h0 : ∀ z ∈ Icc (0:ℝ) 1, 0 ≤ piece f z)
    (h : (L:ℤ)*T*M*base ≤ (R:ℤ)*terms x (moment f) 46) :
    (L:ℝ)/R ≤ weighted x f := by
  let g (j : ℕ) (z : ℝ) := (((x:ℝ)/B)*z)^j / (j.factorial:ℝ) * piece f z
  have cont (j : ℕ) : Continuous (g j) :=
    (((continuous_const.mul continuous_id).pow _).div_const _).mul (piece_cont _)
  have he (j : ℕ) (hj : j ∈ Finset.range 46) :
      ((x:ℝ)/B)^j/j.factorial * (moment f j:ℝ) =
      (M:ℝ)*base * ∫ z in (0:ℝ)..1, g j z := by
    have eq (z : ℝ) : g j z = (((x:ℝ)/B)^j/j.factorial / base) * (z^j * val f z) := by
      unfold g piece
      rw [mul_pow]; ring
    simp_rw [eq]
    rw [intervalIntegral.integral_const_mul,
      moment_spec f j (by have := Finset.mem_range.mp hj; omega)]
    have := base_pos
    field_simp
  have ht := terms_spec x (moment f) 46 le_rfl
  rw [Finset.sum_congr rfl he, ← Finset.mul_sum,
    ← intervalIntegral.integral_finsetSum (fun j _ => (cont j).intervalIntegrable _ _)] at ht
  have hh : (L:ℝ)*T*M*base ≤ (R:ℝ)*terms x (moment f) 46 := by exact_mod_cast h
  rw [ht] at hh
  have hi : Continuous (fun z => Real.exp (((x:ℝ)/B)*z) * piece f z) :=
    (continuous_const.mul continuous_id).rexp.mul (piece_cont _)
  refine le_trans ?_ (intervalIntegral.integral_mono_on zero_le_one
    ((continuous_finsetSum (Finset.range 46) (fun j _ => cont j)).intervalIntegrable _ _)
    (hi.intervalIntegrable _ _) ?_)
  · rw [div_le_iff₀ R_pos]
    apply le_of_mul_le_mul_right _ (mul_pos (mul_pos T_pos M_pos) base_pos)
    linarith only [hh]
  · intro z hz
    dsimp only [g]
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg
      (mul_nonneg (by positivity) hz.1) _) (h0 z hz)

end Sharp.IID.Upper
