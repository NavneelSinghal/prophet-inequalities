module

public import ProphetSecretary.Proofs.Fixed.CertPrepared
import Mathlib.Tactic.Ring

/-! Separate even and odd terms of the fixed-point exponential. The kernel
can evaluate all powers and the recurrence using natural number arithmetic.
The sign is applied only once, before the original rounded division. -/

@[expose] public section
namespace Sharp.Fixed.Cert.Fast
open IID.Middle

def scale : ℕ := 10^40

def parts (a : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 =>
    let p := parts a n
    let d := scale * (n+1)
    if n % 2 = 0 then ((p.1 + a^n)*d,p.2*d)
    else (p.1*d,(p.2 + a^n)*d)

private theorem parts_spec (a n : ℕ) :
    ((parts a n).1 : ℤ) + (parts a n).2 = Q.expNum a Q.scale n ∧
    ((parts a n).1 : ℤ) - (parts a n).2 = Q.expNum (-(a:ℤ)) Q.scale n := by
  induction n with
  | zero => simp [parts,Q.expNum]
  | succ n ih =>
    simp only [parts,Q.expNum,← ih.1,← ih.2]
    have hs : (scale : ℤ) = Q.scale := by decide
    by_cases h : n % 2 = 0
    · simp only [ite_eq_left h,(Nat.even_iff.mpr h).neg_pow]
      push_cast
      rw [hs]
      constructor <;> ring
    · simp only [ite_eq_right h,(Nat.odd_iff.mpr (by omega : n % 2 = 1)).neg_pow]
      push_cast
      rw [hs]
      constructor <;> ring

set_option maxHeartbeats 1500000 in
/-- Specialize once to the checker's 37 terms, so subsequent kernel checks
do not have to evaluate a recursive pair or test parity. -/
def polynomial : {f : ℕ → ℕ × ℕ // ∀ a, parts a 37 = f a} := by
  refine' ⟨_,?_⟩
  swap
  intro a
  simp [parts,scale]
  have add (i j : ℕ) : i + j = Nat.add i j := rfl
  have mul (i j : ℕ) : i * j = Nat.mul i j := rfl
  have pow (i j : ℕ) : i ^ j = Nat.pow i j := rfl
  simp only [add,mul,pow]
  rfl

def numerator : ℤ → ℤ
  | .ofNat a => let p := polynomial.val a; (p.1 : ℤ) + p.2
  | .negSucc n => let p := polynomial.val (n+1); (p.1 : ℤ) - p.2

theorem numerator_eq (x : ℤ) : numerator x = Q.expNum x Q.scale 37 := by
  cases x with
  | ofNat a =>
    simp only [numerator,← polynomial.property]
    exact (parts_spec a 37).1
  | negSucc n =>
    simp only [numerator,← polynomial.property]
    exact (parts_spec (n+1) 37).2

def ex (a : Q) : Q :=
  let d := Q.seriesDen Q.scale 37
  ⟨Q.scale * numerator a.lo / d - 1, Q.ceil (Q.scale * numerator a.hi) d + 1⟩

theorem ex_eq (a : Q) : a.ex = ex a := by
  simp only [Q.ex,ex,numerator_eq]

end Sharp.Fixed.Cert.Fast
