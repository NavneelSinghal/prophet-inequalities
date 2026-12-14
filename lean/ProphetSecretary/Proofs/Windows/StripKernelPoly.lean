module

public import ProphetSecretary.Proofs.Common.PackedPolynomial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The offsets, speeds and debit controls in a probability strip are
Bernstein polynomials of degree two. The packed form absorbs the middle
factor of two before any sign comparisons. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.Poly
open Sharp.PackedPolynomial

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

def B : ℕ := 2^768
def H := B+1

def linear (a b : ℕ) := Nat.add a (Nat.mul b B)
def quadratic (a b c : ℕ) :=
  Nat.add (Nat.add a (Nat.mul (Nat.mul 2 b) B)) (Nat.mul c (B^2))

def lin (u : ℝ) (a b : ℕ) : ℝ := a*(1-u)+b*u
def square (u : ℝ) (a b c : ℕ) : ℝ := a*(1-u)^2+2*b*(1-u)*u+c*u^2

variable {a b c n : ℕ} {u : ℝ}

theorem one (u : ℝ) : Rep 767 1 2 H u 1 := by
  have h := (Rep.xVar 767 u).add (Rep.complement 767 u)
  rw [add_sub_cancel] at h
  exact h

theorem scalar (u : ℝ) (ha : a ≤ n) : Rep 767 0 n a u a :=
  (Rep.ofNat 767 a u).weaken ha

theorem linear_rep (u : ℝ) (ha : a ≤ n) (hb : b ≤ n) :
    Rep 767 1 (n+n) (linear a b) u (lin u a b) := by
  have h := ((scalar u ha).mul (Rep.complement 767 u)).add
    ((scalar u hb).mul (Rep.xVar 767 u))
  change Rep 767 1 (n*1+n*1) (a*1+b*B) u (lin u a b) at h
  rw [mul_one,mul_one] at h
  exact h

theorem quadratic_rep (u : ℝ) (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n) :
    Rep 767 2 (4*n) (quadratic a b c) u (square u a b c) := by
  have l := Rep.complement 767 u
  have r := Rep.xVar 767 u
  have t := (scalar u ha).mul (l.pow 2)
  have m := (((Rep.ofNat 767 2 u).mul (scalar u hb)).mul l).mul r
  have v := (scalar u hc).mul (r.pow 2)
  have h := (t.add m).add v
  change Rep 767 2 (n*1^2+2*n*1*1+n*1^2)
      (a*1^2+2*b*1*B+c*B^2) u _ at h
  rw [show n*1^2+2*n*1*1+n*1^2 = 4*n by ring, one_pow, mul_one, mul_one] at h
  norm_num at h
  exact h

end Sharp.Windows.StripDP.Poly
