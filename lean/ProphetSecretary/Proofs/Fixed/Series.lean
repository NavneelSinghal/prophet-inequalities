module

public import ProphetSecretary.Proofs.Fixed.Cells
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Interpretation of the integer comparisons in Cells.lean. -/

open Real MeasureTheory Set

@[expose] public section
noncomputable section
namespace Sharp.Fixed.Cutoff

def Q.rep (a : Q) (x : ℝ) : Prop := (a.n:ℝ) = x*a.d

namespace Q.rep
variable {a b : Q} {x y : ℝ}

theorem plus (h : a.rep x) (g : b.rep y) : (a+b).rep (x+y) := by
  change ((a.n*b.d+b.n*a.d:ℤ):ℝ) = (x+y)*((a.d*b.d:ℤ):ℝ)
  push_cast
  unfold Q.rep at h g
  rw [h,g]; ring

theorem minus (h : a.rep x) (g : b.rep y) : (a-b).rep (x-y) := by
  change ((a.n*b.d-b.n*a.d:ℤ):ℝ) = (x-y)*((a.d*b.d:ℤ):ℝ)
  push_cast
  unfold Q.rep at h g
  rw [h,g]; ring

theorem times (h : a.rep x) (g : b.rep y) : (a*b).rep (x*y) := by
  change ((a.n*b.n:ℤ):ℝ) = (x*y)*((a.d*b.d:ℤ):ℝ)
  push_cast
  unfold Q.rep at h g
  rw [h,g]; ring

theorem over (h : a.rep x) (g : b.rep y) (hy : y ≠ 0) : (a/b).rep (x/y) := by
  change ((a.n*b.d:ℤ):ℝ) = (x/y)*((a.d*b.n:ℤ):ℝ)
  push_cast
  unfold Q.rep at h g
  rw [h,g]
  field_simp

theorem lt (h : a.rep x) (g : b.rep y) (hcheck : a.lt b = true) : x < y := by
  simp only [Q.lt, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  have ha : (0:ℝ) < a.d := by exact_mod_cast hcheck.1.1
  have hb : (0:ℝ) < b.d := by exact_mod_cast hcheck.1.2
  have hxy : (a.n:ℝ)*b.d < (b.n:ℝ)*a.d := by exact_mod_cast hcheck.2
  unfold Q.rep at h g
  rw [h,g] at hxy
  exact lt_of_mul_lt_mul_right (show x*((a.d:ℝ)*b.d) < y*((a.d:ℝ)*b.d) by
    linarith only [hxy]) (mul_pos ha hb).le

end Q.rep

def lower (x : ℝ) := ∑ i ∈ Finset.range 15, x^i / i.factorial
def upper (x : ℝ) := lower x + 2*x^15 / (Nat.factorial 15 : ℝ)
def altLog (x : ℝ) := ∑ i ∈ Finset.range 15, (-x)^i*x/(i+1:ℕ)

theorem lower_rep {x d : ℕ} (hd : 0 < d) :
    (elo x d).rep (lower ((x:ℝ)/d)) := by
  suffices ∀ n : ℕ, (expNum x d n : ℝ) =
      (∑ i ∈ Finset.range n, ((x:ℝ)/d)^i / i.factorial) * (d^n * (n.factorial:ℝ)) by
    simpa only [Q.rep, elo, q, lower, den, Int.cast_natCast, Int.cast_mul, Int.cast_pow,
      Nat.cast_mul, Nat.cast_pow]
      using this 15
  intro n
  induction n with
  | zero => simp [expNum]
  | succ n ih =>
    rw [expNum, Nat.factorial_succ, Finset.sum_range_succ]
    push_cast
    rw [ih, add_mul, div_pow]
    have hn : (0:ℝ) < n.factorial := by positivity
    field_simp
    ring

theorem upper_rep {x d : ℕ} (hd : 0 < d) :
    (ehi x d).rep (upper ((x:ℝ)/d)) := by
  have h := lower_rep (x := x) hd
  simp only [Q.rep, ehi, elo, q, den, upper] at *
  push_cast at h ⊢
  rw [h, add_mul, div_pow]
  have hn : (0:ℝ) < (Nat.factorial 15 : ℝ) := by positivity
  field_simp

theorem log_rep {x d : ℕ} (hd : 0 < d) :
    (logs x d).rep (altLog ((x:ℝ)/d)) := by
  suffices ∀ n : ℕ, (logNum x d n : ℝ) =
      (∑ i ∈ Finset.range n, (-((x:ℝ)/d))^i * ((x:ℝ)/d) / (i+1:ℕ)) *
        (d^n * (n.factorial:ℝ)) by
    simpa only [Q.rep, logs, q, altLog, den, Int.cast_natCast, Int.cast_mul, Int.cast_pow,
      Nat.cast_mul, Nat.cast_pow]
      using this 15
  intro n
  induction n with
  | zero => simp [logNum]
  | succ n ih =>
    rw [logNum, Nat.factorial_succ, Finset.sum_range_succ]
    push_cast at ih ⊢
    rw [ih, add_mul, ← neg_div, div_pow]
    generalize (∑ i ∈ Finset.range n, (-((x:ℝ)/d))^i * ((x:ℝ)/d) / ((i:ℝ)+1)) = z
    field_simp
    ring

theorem exp_bounds {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    exp x ∈ Icc (lower x) (upper x) := by
  refine ⟨Real.sum_le_exp_of_nonneg h.1 15, ?_⟩
  apply (Real.exp_bound' h.1 h.2 (n := 15) (by decide)).trans
  unfold upper lower
  apply add_le_add_right
  have hx := pow_nonneg h.1 15
  norm_num [Nat.factorial]
  linarith

theorem one_le_lower {x : ℝ} (hx : 0 ≤ x) : 1 ≤ lower x := by
  unfold lower
  simpa using Finset.single_le_sum (s := Finset.range 15)
    (f := fun i : ℕ => x^i / i.factorial)
    (fun i _ => by positivity) (Finset.mem_range.mpr (by decide : 0 < 15))

/-- The derivative of the degree-15 alternating sum is a geometric
sum. Its excess over 1/(1+t) is t^15/(1+t), nonnegative for t ≥ 0. -/
theorem altLog_bound {x : ℝ} (hx : 0 ≤ x) : log (1+x) ≤ altLog x := by
  have hpos : 0 < 1+x := by linarith
  have hi : IntervalIntegrable (fun t : ℝ => 1/(1+t)) volume 0 x := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx]
    exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun t ht => ne_of_gt (by change 0 < 1+t; linarith [ht.1]))
  have hf (i : ℕ) : IntervalIntegrable (fun t : ℝ => (-t)^i) volume 0 x :=
    (continuous_id.neg.pow i).intervalIntegrable _ _
  have hs : IntervalIntegrable (fun t : ℝ => ∑ i ∈ Finset.range 15, (-t)^i)
      volume 0 x := by
    apply Continuous.intervalIntegrable
    exact continuous_finsetSum _ (fun i _ => continuous_id.neg.pow i)
  have he : (∫ t in (0:ℝ)..x, 1/(1+t)) = log (1+x) := by
    rw [intervalIntegral.integral_comp_add_left (fun t : ℝ => 1/t), add_zero,
      integral_one_div_of_pos zero_lt_one hpos, div_one]
  rw [← he]
  calc
    _ ≤ ∫ t in (0:ℝ)..x, ∑ i ∈ Finset.range 15, (-t)^i := by
      apply intervalIntegral.integral_mono_on hx hi hs
      intro t ht
      rw [div_le_iff₀ (by linarith [ht.1] : 0 < 1+t)]
      have hg := geom_sum_mul (-t) 15
      rw [neg_pow] at hg
      norm_num at hg
      linarith only [hg, pow_nonneg ht.1 15]
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum (fun i _ => hf i)]
      apply Finset.sum_congr rfl
      intro i _
      rw [show (fun t : ℝ => (-t)^i) = (fun t => (-1:ℝ)^i * t^i) from by
        funext t; rw [← mul_pow, neg_one_mul]]
      rw [intervalIntegral.integral_const_mul, integral_pow]
      rw [zero_pow (by omega : i+1 ≠ 0)]
      push_cast
      ring

end Sharp.Fixed.Cutoff
