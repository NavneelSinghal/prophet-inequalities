module

public import ProphetSecretary.Proofs.IID.MiddleExpr
public import ProphetSecretary.Proofs.IID.MiddleArcsData
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The two normalized fields of anchor.py. State 0 carries the rate.
The polynomial and its derivative are evaluated in the shifted variable
z = 2r - 1 using the same fixed scale as the Taylor series. -/
@[expose] public section
open Real Set
namespace Sharp.IID.Middle.Fields
open Expr

def cInt : ℤ := 7226353826795860626343151147862000000000
def δInt : ℤ := 868531943942167370000000000000000000000
def τInt : ℤ := 402554148599110210000000000000000000000

def shapeInt : List ℤ :=
  [533022138693358270000000000000000000000,
   -99947093305678610000000000000000000,
   648241519798054650000000000000000000,
   32325519286954419000000000000000000,
   2479146480528759000000000000000000,
   176936421010185960000000000000000,
   13143628193441510000000000000000,
   1008844259671639000000000000000]

variable {n : ℕ}

def one : Expr n := num Q.scale
def two : Expr n := num (Q.scale + Q.scale)
def sub (a b : Expr n) : Expr n := add a (neg b)
def z : Expr n := sub (mul two time) one
def w : Expr n := mul time (sub one time)

def shape : List ℤ → Expr n
  | [] => num 0
  | c::cs => add (num c) (mul (shape cs) z)

def slope : List ℤ → Expr n
  | [] => num 0
  | _::cs => add (mul (slope cs) z) (shape cs)

def early : Expr n := mul (num τInt) (add time (mul w (shape shapeInt)))

def speed : Expr n := mul (num τInt)
  (add (add one (mul (sub one (mul two time)) (shape shapeInt)))
    (mul (mul two w) (slope shapeInt)))

def first : Fin 4 → Expr 4 :=
  let l := state 0
  let T := state 1
  let k := state 2
  let len := sub l (num δInt)
  let rank := mul len time
  let omega := div (mul (mul len (num cInt)) (ex (neg rank))) (sub one T)
  ![num 0, div omega k, mul (neg rank) omega, mul omega (ex (mul l T))]

def second : Fin 7 → Expr 7 :=
  let l := state 0
  let T := state 1
  let k := state 2
  let B := state 4
  let K := state 5
  let P := state 6
  let rank := add (sub l (num δInt)) (mul (num δInt) time)
  let omega := div (sub (mul (mul (num δInt) (num cInt)) (ex (neg rank))) (mul speed P))
    (sub one T)
  ![num 0, div omega k, mul (neg rank) omega,
    add (mul omega (ex (mul l T))) (mul (mul (mul (sub l rank) (ex (mul l early))) P) speed),
    div (mul (mul (mul speed (sub one early)) K) (ex B)) (num cInt),
    mul (mul (neg speed) B) K,
    mul speed (sub K (mul rank P))]

def Solves (F : Fin n → Expr n) (x : ℝ → Fin n → ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt x (fun i => eval t (x t) (F i)) (Icc 0 1) t

end Sharp.IID.Middle.Fields
