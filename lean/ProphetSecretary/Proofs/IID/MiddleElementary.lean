module

public import ProphetSecretary.Proofs.IID.MiddleElementaryData
public import ProphetSecretary.Proofs.IID.MiddleArithmetic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Signed exponential and logarithm enclosures for the middle policy.
The series are evaluated only at the two endpoints. Monotonicity then
encloses all intermediate inputs without repeated interval widening. -/

@[expose] public section
noncomputable section
open Real Set
namespace Sharp.IID.Middle.Q

private lemma den_pos {d : ℤ} (hd : 0 < d) (n : ℕ) : 0 < seriesDen d n :=
  mul_pos (pow_pos hd _) (Int.natCast_pos.mpr (Nat.factorial_pos n))

private lemma en_spec (a d : ℤ) (hd : 0 < d) (n : ℕ) :
    (expNum a d n : ℝ) = (∑ i ∈ Finset.range n, ((a:ℝ)/d)^i / i.factorial) *
      ((d:ℝ)^n * n.factorial) := by
  induction n with
  | zero => simp [expNum]
  | succ n ih =>
    rw [expNum, Nat.factorial_succ, Finset.sum_range_succ]
    push_cast
    rw [ih, add_mul, div_pow]
    have hn : (0:ℝ) < n.factorial := by positivity
    have hd' : (0:ℝ) < d := Int.cast_pos.mpr hd
    field_simp
    ring

private def L (w : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, w^(i+1) / ((i:ℝ)+1)

private lemma next_ln (a d : ℤ) (n : ℕ) :
    (logNum a d (n+1) : ℝ) = (logNum a d n:ℝ)*d*((n:ℝ)+1) +
      ((a:ℝ)^(n+1) - (-(a:ℝ))^(n+1)) * n.factorial := by
  rw [logNum]
  split_ifs with h
  · rw [(Nat.odd_iff.mpr (by omega : (n+1)%2 = 1)).neg_pow]
    push_cast
    ring
  · rw [(Nat.even_iff.mpr (by omega : (n+1)%2 = 0)).neg_pow]
    push_cast
    ring

private lemma ln_spec (a d : ℤ) (hd : 0 < d) (n : ℕ) :
    (logNum a d n : ℝ) = (L ((a:ℝ)/d) n - L (-((a:ℝ)/d)) n) *
      ((d:ℝ)^n * n.factorial) := by
  induction n with
  | zero => simp [logNum,L]
  | succ n ih =>
    unfold L at *
    rw [next_ln, ih, Nat.factorial_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ← neg_div]
    push_cast
    simp only [div_pow]
    have hd' : (0:ℝ) < d := Int.cast_pos.mpr hd
    field_simp
    ring

private lemma en_tail (x : ℝ) (hx : |x| ≤ 1) :
    |exp x - ∑ i ∈ Finset.range 37, x^i / i.factorial| ≤ val 1 := by
  refine (Real.exp_bound hx (n:=37) (by decide)).trans ?_
  refine (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) hx)).trans ?_
  norm_num [val,scale,Nat.factorial]

private lemma small_tail (z : ℝ) (hz : |z| ≤ 1/4) :
    |L z 67 + log (1-z)| ≤ val 1 / 2 := by
  refine (Real.abs_log_sub_add_sum_range_le (by linarith : |z| < 1) 67).trans ?_
  calc
    _ ≤ (1/4:ℝ)^(67+1:ℕ) / (1-1/4) :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hz _)
        (by norm_num) (sub_le_sub le_rfl hz)
    _ ≤ _ := by norm_num [val,scale]

private lemma ln_tail (z : ℝ) (hz : |z| ≤ 1/4) :
    |log ((1+z)/(1-z)) - (L z 67 - L (-z) 67)| ≤ val 1 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  have ha := abs_le.mp (small_tail z hz)
  have hb := abs_le.mp (small_tail (-z) (by rwa [abs_neg]))
  rw [sub_neg_eq_add] at hb
  rw [Real.log_div (by linarith) (by linarith), abs_le]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

private lemma rounded {a d : ℤ} {x y : ℝ} (hd : 0 < d) (he : (a:ℝ) = y * d)
    (ht : |x - y| ≤ val 1) :
    val (scale * a / d - 1) ≤ x ∧ x ≤ val (ceil (scale * a) d + 1) := by
  have hl := val_ediv_le (a := scale*a) hd
  have hu := le_val_ceil (a := scale*a) hd
  have h : val (scale*a) / d = y := by
    rw [mul_comm scale, val_mul_scale, he, mul_div_cancel_right₀ _ (Int.cast_pos.mpr hd).ne']
  have hh := abs_le.mp ht
  rw [sub_eq_add_neg, val_add, val_neg, val_add]
  constructor <;> linarith only [hl,hu,h,hh.1,hh.2]

private lemma en_point (a : ℤ) (ha : |val a| ≤ 1) :
    val (scale * expNum a scale 37 / seriesDen scale 37 - 1) ≤ exp (val a) ∧
    exp (val a) ≤ val (ceil (scale * expNum a scale 37) (seriesDen scale 37) + 1) := by
  have hs := Int.cast_pos.mp scale_pos
  refine rounded (den_pos hs _) ?_ (en_tail _ ha)
  simp only [seriesDen,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  exact en_spec _ _ hs _

private lemma ln_point (a : ℤ) (ha : 3*scale ≤ 5*a) (hb : a ≤ scale) :
    let d := a + scale
    val (scale * logNum (a-scale) d 67 / seriesDen d 67 - 1) ≤ log (val a) ∧
    log (val a) ≤ val (ceil (scale * logNum (a-scale) d 67) (seriesDen d 67) + 1) := by
  have hs := Int.cast_pos.mp scale_pos
  have hd : 0 < a+scale := by omega
  have hd' : 0 < ((a+scale:ℤ):ℝ) := Int.cast_pos.mpr hd
  let w := ((a-scale:ℤ):ℝ) / ((a+scale:ℤ):ℝ)
  have hw : |w| ≤ 1/4 := by
    rw [abs_le]
    unfold w
    rw [le_div_iff₀ hd',div_le_iff₀ hd']
    have ha' : 3*(scale:ℝ) ≤ 5*(a:ℝ) := by exact_mod_cast ha
    have hb' : (a:ℝ) ≤ scale := by exact_mod_cast hb
    push_cast
    constructor <;> linarith only [ha',hb']
  have hw' : val a = (1+w)/(1-w) := by
    rw [eq_div_iff (by linarith [(abs_le.mp hw).2] : 1-w ≠ 0)]
    unfold val w
    have := scale_pos
    field_simp
    push_cast
    ring
  have ht := ln_tail w hw
  rw [← hw'] at ht
  refine rounded (den_pos hd _) ?_ ht
  rw [seriesDen, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  exact ln_spec _ _ hd _

variable {a : Q} {x : ℝ}

theorem Holds.ex (ha : a.Holds x) (h : a.expOK = true) : a.ex.Holds (Real.exp x) := by
  simp only [expOK,Bool.and_eq_true,decide_eq_true_eq] at h
  have hl := val_le.mpr h.1
  have hu := val_le.mpr h.2
  rw [val_neg,val_scale] at hl
  rw [val_scale] at hu
  exact ⟨(en_point a.lo (abs_le.mpr ⟨hl,ha.1.trans (ha.2.trans hu)⟩)).1.trans
      (exp_le_exp.mpr ha.1),
    (exp_le_exp.mpr ha.2).trans
      (en_point a.hi (abs_le.mpr ⟨hl.trans (ha.1.trans ha.2),hu⟩)).2⟩

theorem Holds.ln (ha : a.Holds x) (h : a.logOK = true) : a.ln.Holds (Real.log x) := by
  simp only [logOK,Bool.and_eq_true,decide_eq_true_eq] at h
  have hm := val_le.mp (ha.1.trans ha.2)
  have hl : 0 < val a.lo := by
    have := Int.cast_pos.mp scale_pos
    rw [← val_zero,val_lt]
    omega
  exact ⟨(ln_point a.lo h.1 (hm.trans h.2)).1.trans (Real.log_le_log hl ha.1),
    (Real.log_le_log (hl.trans_le ha.1) ha.2).trans (ln_point a.hi (by omega) h.2).2⟩

end Sharp.IID.Middle.Q
