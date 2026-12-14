module

public import ProphetSecretary.Proofs.IID.MiddleElementary
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Rational bounds from the signed fixed-point series for the middle range.
For the logarithm, scale the input by a power of 3/5 so its reciprocal lies
between 3/5 and 1. -/

@[expose] public section
namespace Sharp.Windows.Strip.Exact

open IID.Middle

namespace SeriesBox

def box (x : ℚ) : Q :=
  ⟨x.num * Q.scale / x.den, Q.ceil (x.num * Q.scale) x.den⟩

theorem box_holds (x : ℚ) : (box x).Holds (x:ℝ) := by
  have hd : 0 < (x.den:ℤ) := by exact_mod_cast x.den_pos
  have he : Q.val (x.num * Q.scale) / (x.den:ℤ) = (x:ℝ) := by
    rw [Q.val_mul_scale, Int.cast_natCast, Rat.cast_def]
  rw [← he]
  exact ⟨Q.val_ediv_le hd, Q.le_val_ceil hd⟩

def inside (a : Q) (l h : ℚ) : Bool :=
  decide ((box l).hi ≤ a.lo) && decide (a.hi ≤ (box h).lo)

private theorem val_mono {a b : ℤ} (hab : a ≤ b) : Q.val a ≤ Q.val b :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr hab) Q.scale_pos.le

theorem inside_sound {a : Q} {l h : ℚ} {t : ℝ} (ha : a.Holds t)
    (hu : inside a l h = true) : t ∈ Set.Icc (l:ℝ) h := by
  simp only [inside, Bool.and_eq_true, decide_eq_true_eq] at hu
  exact ⟨(box_holds l).2.trans ((val_mono hu.1).trans ha.1),
    ha.2.trans ((val_mono hu.2).trans (box_holds h).1)⟩

def k (x : ℚ) : ℕ := if x ≤ 5/3 then 0 else if x ≤ 25/9 then 1 else 2

def reduced (x : ℚ) : Q := box ((x * (3/5)^k x)⁻¹)

def logBox (x : ℚ) : Q :=
  (reduced x).ln.neg.sub ((Q.nat (k x)).mul (box (3/5)).ln)

theorem log_holds (x : ℚ) (hx : x ≠ 0) (hr : (reduced x).logOK = true) :
    (logBox x).Holds (Real.log x) := by
  have hc := (box_holds (3/5)).ln (by decide +kernel)
  have he := ((box_holds ((x * (3/5)^k x)⁻¹)).ln hr).neg.sub ((Q.nat_holds (k x)).mul hc)
  have hx' : (x:ℝ) ≠ 0 := by exact_mod_cast hx
  push_cast at he
  rw [Real.log_inv, Real.log_mul hx' (by positivity), Real.log_pow,
    neg_neg, add_sub_cancel_right] at he
  exact he

end SeriesBox

open SeriesBox

def expOK (x l h : ℚ) : Bool :=
  if x = 0 then inside (Q.nat 1) l h
  else (box x).expOK && inside (box x).ex l h

def logOK (x l h : ℚ) : Bool :=
  if x = 1 then inside (Q.nat 0) l h
  else decide (x ≠ 0) && (reduced x).logOK && inside (logBox x) l h

theorem exp_sound {x l h : ℚ} (hok : expOK x l h = true) :
    Real.exp (x:ℝ) ∈ Set.Icc (l:ℝ) h := by
  unfold expOK at hok
  split at hok
  · subst x
    simpa using inside_sound (Q.nat_holds 1) hok
  · obtain ⟨hr,hu⟩ := Bool.and_eq_true_iff.mp hok
    exact inside_sound ((box_holds x).ex hr) hu

theorem log_sound {x l h : ℚ} (hok : logOK x l h = true) :
    Real.log (x:ℝ) ∈ Set.Icc (l:ℝ) h := by
  unfold logOK at hok
  split at hok
  · subst x
    simpa using inside_sound (Q.nat_holds 0) hok
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact inside_sound (log_holds x hok.1.1 hok.1.2) hok.2

end Sharp.Windows.Strip.Exact
