module

public import ProphetSecretary.Companion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
open Real Set

namespace Sharp.IID.Upper

/-- Low degree first. Each use fixes a common denominator for all
coefficients so the kernel checks only integer arithmetic. -/
abbrev Coeffs := List ℤ
def scale (s : ℤ) (f : Coeffs) := f.map (s * ·)
def plus : Coeffs → Coeffs → Coeffs
  | [], g => g
  | f, [] => f
  | a::f, b::g => (a+b)::plus f g

def times : Coeffs → Coeffs → Coeffs
  | [], _ => []
  | a::f, g => plus (scale a g) (0::times f g)

def evalZ : Coeffs → ℤ → ℤ
  | [], _ => 0
  | a::f, x => a + x*evalZ f x

def derivativeAux (j : ℕ) : Coeffs → Coeffs
  | [] => []
  | a::f => (a*(j:ℤ)) :: derivativeAux (j+1) f

def derivative (f : Coeffs) : Coeffs := derivativeAux 1 f.tail

noncomputable def val : Coeffs → ℝ → ℝ
  | [], _ => 0
  | a::f, x => a + x*val f x

theorem val_scale (s : ℤ) (f : Coeffs) (x : ℝ) :
    val (scale s f) x = s * val f x := by
  induction f with
  | nil => simp [scale,val]
  | cons a f ih =>
    rw [show scale s (a::f) = (s*a)::scale s f from rfl, val, val, ih, Int.cast_mul]
    ring

theorem val_plus (f g : Coeffs) (x : ℝ) :
    val (plus f g) x = val f x + val g x := by
  induction f generalizing g with
  | nil => simp [plus,val]
  | cons a f ih =>
    cases g with
    | nil => simp [plus,val]
    | cons b g =>
      rw [plus, val, val, val, ih, Int.cast_add]
      ring

theorem val_times (f g : Coeffs) (x : ℝ) :
    val (times f g) x = val f x * val g x := by
  induction f with
  | nil => simp [times,val]
  | cons a f ih =>
    rw [times, val_plus, val_scale, val, val, ih, Int.cast_zero]
    ring

theorem val_Z (f : Coeffs) (x : ℤ) : val f x = (evalZ f x:ℝ) := by
  induction f with
  | nil => simp [val,evalZ]
  | cons _ f ih => simp [val,evalZ,ih]

theorem val_cont (f : Coeffs) : Continuous (val f) := by
  induction f with
  | nil => exact continuous_const
  | cons a f ih => exact continuous_const.add (continuous_id.mul ih)

theorem val_derivativeAux (j : ℕ) (f : Coeffs) (x : ℝ) :
    val (derivativeAux j f) x = j * val f x + x * val (derivative f) x := by
  induction f generalizing j with
  | nil => simp [derivativeAux,derivative,val]
  | cons a f ih =>
    simp only [derivative, List.tail_cons, derivativeAux, val]
    rw [ih,ih 1]
    push_cast
    ring

theorem val_hasDeriv (f : Coeffs) (x : ℝ) :
    HasDerivAt (val f) (val (derivative f) x) x := by
  induction f with
  | nil => simpa [val,derivative,derivativeAux] using hasDerivAt_const x (0:ℝ)
  | cons a f ih =>
    have h := ((hasDerivAt_id' x).mul ih).const_add (a:ℝ)
    rw [show derivative (a::f) = derivativeAux 1 f from rfl, val_derivativeAux]
    rw [Nat.cast_one]
    convert h using 1
    ext t
    rw [val]
    rfl

/-- Coefficients of ((1-x)^n - 1)/x. -/
def om : ℕ → Coeffs
  | 0 => []
  | n+1 => plus (om n) (scale (-1) (1::om n))

theorem val_om (n : ℕ) (x : ℝ) : 1 + x * val (om n) x = (1-x)^n := by
  induction n with
  | zero => simp [om,val]
  | succ n ih =>
    rw [pow_succ, ← ih, om, val_plus, val_scale, val]
    push_cast
    ring

/-- Strip off a*(1-x)^n and divide by x. Iterating extracts exactly
the Bernstein coefficients multiplied by the positive binomial factors. -/
def bern : ℕ → Coeffs → Bool
  | 0, [a] => decide (0 < a)
  | n+1, a::f => decide (0 < a) && bern n (plus f (scale (-a) (om (n+1))))
  | _, _ => false

theorem bern_pos {n : ℕ} {f : Coeffs} (h : bern n f) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) : 0 < val f x := by
  induction n generalizing f with
  | zero =>
    match f with
    | [] => contradiction
    | [a] =>
      have : 0 < a := of_decide_eq_true h
      simpa [val] using this
    | _::_::_ => contradiction
  | succ n ih =>
    cases f with
    | nil => contradiction
    | cons a f =>
      simp only [bern, Bool.and_eq_true, decide_eq_true_eq] at h
      have ha : 0 < (a:ℝ) := by exact_mod_cast h.1
      have hb := ih h.2
      have he : val (a::f) x = a*(1-x)^(n+1) +
          x*val (plus f (scale (-a) (om (n+1)))) x := by
        rw [← val_om, val_plus, val_scale, Int.cast_neg, val]
        ring
      rw [he]
      rcases hx.1.eq_or_lt with rfl | hx'
      · simpa using ha
      · have : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
        positivity

theorem strict_of_bern {n : ℕ} {f : Coeffs} (h : bern n (derivative f)) :
    StrictMonoOn (val f) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (val_cont _).continuousOn ?_
  intro x hx
  rw [(val_hasDeriv f x).deriv]
  exact bern_pos h (interior_subset hx)

end Sharp.IID.Upper
