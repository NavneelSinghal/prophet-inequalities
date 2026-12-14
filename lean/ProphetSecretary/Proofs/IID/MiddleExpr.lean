module

public import ProphetSecretary.Proofs.IID.MiddleSeries
/-! Scalar expressions for the normalized ODEs. A coefficient is an
integer in units of 10⁻⁴⁰. The rate is a state with zero derivative.
The domain checks keep every division away from a zero denominator. -/
@[expose] public section
open Real Set
namespace Sharp.IID.Middle

inductive Expr (n : ℕ) where
  | num (c : ℤ)
  | time
  | state (i : Fin n)
  | add (a b : Expr n)
  | neg (a : Expr n)
  | mul (a b : Expr n)
  | div (a b : Expr n)
  | ex (a : Expr n)

namespace Expr
variable {n : ℕ}

noncomputable def eval (t : ℝ) (x : Fin n → ℝ) : Expr n → ℝ
  | .num c => Q.val c
  | .time => t
  | .state i => x i
  | .add a b => eval t x a + eval t x b
  | .neg a => -eval t x a
  | .mul a b => eval t x a * eval t x b
  | .div a b => eval t x a / eval t x b
  | .ex a => exp (eval t x a)

def regular (t : ℝ) (x : Fin n → ℝ) : Expr n → Prop
  | .num _ | .time | .state _ => True
  | .add a b | .mul a b => regular t x a ∧ regular t x b
  | .neg a | .ex a => regular t x a
  | .div a b => regular t x a ∧ regular t x b ∧ 0 < eval t x b

def range (t : Q) (x : Fin n → Q) : Expr n → Q
  | .num c => Q.exact c
  | .time => t
  | .state i => x i
  | .add a b => (range t x a).add (range t x b)
  | .neg a => (range t x a).neg
  | .mul a b => (range t x a).mul (range t x b)
  | .div a b => (range t x a).div (range t x b)
  | .ex a => (range t x a).ex

def ok (t : Q) (x : Fin n → Q) : Expr n → Bool
  | .num _ | .time | .state _ => true
  | .add a b | .mul a b => ok t x a && ok t x b
  | .neg a => ok t x a
  | .ex a => ok t x a && (range t x a).expOK
  | .div a b => ok t x a && ok t x b && (range t x b).positive

def jet (k : ℕ) (t : Q) (x : Fin n → Series) : Expr n → Series
  | .num c => Series.const (Q.exact c)
  | .time => Series.time t
  | .state i => x i
  | .add a b => Series.add (jet k t x a) (jet k t x b)
  | .neg a => Series.neg (jet k t x a)
  | .mul a b => Series.mul (jet k t x a) (jet k t x b)
  | .div a b => Series.div k (jet k t x a) (jet k t x b)
  | .ex a => Series.ex k (jet k t x a)

end Expr
end Sharp.IID.Middle
