module

public import ProphetSecretary.Proofs.Fixed.DirectRowBox
public import ProphetSecretary.Proofs.Fixed.RaisedCheckLoss
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology
namespace Sharp.Fixed.DirectCheck
open Loss
variable {l L a A r b k x y q G s : ℝ} {f g : Fn} {c : Cells}


namespace Band
open RaisedCheck

/-- Two duration brackets at the right mark endpoint. -/
structure Bracket where
  ru : ℝ
  ru' : ℝ
  hu : ℝ
  hu' : ℝ

/-- Sufficient scalar tests for the inversion of the lower prices. -/
structure Bracket.Valid (j : Bracket) (l a y : ℝ) : Prop where
  pending : j.ru ∈ unit
  pending' : j.ru' ∈ Icc j.ru 1
  spent : j.hu ∈ unit
  spent' : j.hu' ∈ Icc j.hu 1
  Ulo : (affine l a).U j.ru ≤ y
  Uhi : j.ru' = 1 ∨ y ≤ (affine l a).U j.ru'
  vlo : (affine l a).v j.hu ≤ y
  vhi : j.hu' = 1 ∨ y ≤ (affine l a).v j.hu'

def Bracket.gap (j : Bracket) (l a y : ℝ) :=
  (j.ru'-j.ru)*pos (y-(affine l a).U j.ru) +
    (j.hu'-j.hu)*pos (y-(affine l a).v j.hu)

variable (d : Band) (m : Cell)

/-- The lower durations must certify both thresholds at the left
endpoint. In the raised case they may extend beyond the root. -/
structure Valid : Prop where
  pending : m.r ∈ unit
  spent : m.h ∈ Icc m.r 1
  U : (affine d.l d.a).U m.r ≤ m.lo
  v : (affine d.l d.a).v m.h ≤ m.lo

def plan (l a β : ℝ) := { affine l a with α := β }

def profile (l a β x : ℝ) :=
  ∫ w, eval (plan l a β) (fun u => pos (x-u.2)) w ∂timeLaw

def cost (l a β r h c x : ℝ) :=
  ∫ w, eval (plan l a β) (fun u =>
    pos (earlier r h u.1.1 u.1.2 - c) * pos (x-u.2)) w ∂timeLaw

def raw (r k : ℝ) :=
  (1/2+k/12)*profile d.L d.A d.a m.hi - cost d.l d.a d.A m.r m.h 0 m.lo +
    (1-exp (k-r))*cost d.L d.A d.a m.r m.h (1/2) m.hi

def pen (H : ℝ) :=
  if 1/2 ≤ m.r then 0 else
    d.L/240 + pos (H-m.lo)*((1-d.a^2)/2*pos (1/2-m.h) + pos (1/2-d.a)^2/4)

end Band
end Sharp.Fixed.DirectCheck
