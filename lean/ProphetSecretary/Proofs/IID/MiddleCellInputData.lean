module

public import ProphetSecretary.Proofs.IID.MiddleCanonical
public import ProphetSecretary.Proofs.IID.MiddleAugmentData

/-! Initial and matching conditions for the two normalized arcs with
one or two differentiations in the rate. Both first variations start
in the rate direction. The mixed variation starts at zero. -/
@[expose] public section
open Real Set
namespace Sharp.IID.Middle
open Expr

namespace Cell

def start (l : ℝ) : Fin 4 → ℝ := ![l,0,1,0]
def dStart : Fin 4 → ℝ := ![1,0,0,0]
def join (l : ℝ) (x : Fin 4 → ℝ) : Fin 7 → ℝ := ![l,x 1,x 2,x 3,0,1,0]
def dJoin (l : ℝ) (x : Fin 4 → ℝ) : Fin 7 → ℝ := ![l,x 1,x 2,x 3,0,0,0]

def start1 (l : ℝ) : Fin 8 → ℝ := Fin.append (start l) dStart
def start2 (l : ℝ) : Fin 16 → ℝ := Fin.append (start1 l) (Fin.append dStart (0 : Fin 4 → ℝ))

def join1 (l : ℝ) (x : Fin 8 → ℝ) : Fin 14 → ℝ :=
  Fin.append (join l (primal x)) (dJoin 1 (tangent x))

def join2 (l : ℝ) (x : Fin 16 → ℝ) : Fin 28 → ℝ :=
  Fin.append (join1 l (primal x))
    (Fin.append (dJoin 1 (primal (tangent (n := 8) x))) (dJoin 0 (tangent (tangent (n := 8) x))))

end Cell

structure SinglePair (l : ℝ) (x : ℝ → Fin 8 → ℝ) (y : ℝ → Fin 14 → ℝ) : Prop where
  first : Fields.Solves (augment Fields.first) x
  second : Fields.Solves (augment Fields.second) y
  start : x 0 = Cell.start1 l
  join : y 0 = Cell.join1 l (x 1)
  pair : PairSol l (fun t => primal (x t)) (fun t => primal (y t))

structure DoublePair (l : ℝ) (x : ℝ → Fin 16 → ℝ) (y : ℝ → Fin 28 → ℝ) : Prop where
  first : Fields.Solves (augment (augment Fields.first)) x
  second : Fields.Solves (augment (augment Fields.second)) y
  start : x 0 = Cell.start2 l
  join : y 0 = Cell.join2 l (x 1)
  pair : PairSol l (fun t => primal (primal (n := 8) (x t)))
    (fun t => primal (primal (n := 14) (y t)))

theorem DoublePair.toSingle {l : ℝ} {x : ℝ → Fin 16 → ℝ} {y : ℝ → Fin 28 → ℝ}
    (h : DoublePair l x y) :
    SinglePair l (fun t => primal (n := 8) (x t)) (fun t => primal (n := 14) (y t)) := by
  refine ⟨project h.first,project h.second,?_,?_,h.pair⟩
  · rw [h.start,Cell.start2,primal_append]
  · rw [h.join,Cell.join2,primal_append]

end Sharp.IID.Middle
