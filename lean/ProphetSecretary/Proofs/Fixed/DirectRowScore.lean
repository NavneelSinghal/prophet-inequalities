module

public import ProphetSecretary.Proofs.Fixed.DirectRowData
public import ProphetSecretary.Proofs.Fixed.CheckMomentData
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
variable {d : Band} {m : Cell} {j : Bracket}


open CheckMoment

def prof (d : Band) (m : Cell) (j : Bracket) :=
  prefU d.L d.A j.ru m.hi + prefV d.L d.A j.hu m.hi d.a + j.gap d.L d.A m.hi

def neg (d : Band) (m : Cell) :=
  pos (F d.l d.a m.r m.lo + K d.l d.a m.r m.h 0 m.lo d.A)

def late (d : Band) (m : Cell) :=
  pos (F d.L d.A (pos (m.r-1/2)) m.hi + K d.L d.A m.r m.h (1/2) m.hi d.a)

def score (d : Band) (m : Cell) (j : Bracket) (r k : ℝ) :=
  (1/2+k/12)*d.prof m j - d.neg m + (1-exp (k-r))*d.late m

end Band
end Sharp.Fixed.DirectCheck
