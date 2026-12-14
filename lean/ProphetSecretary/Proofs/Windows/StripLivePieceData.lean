module

public import ProphetSecretary.Proofs.Windows.StripPotential
public import ProphetSecretary.Proofs.Windows.StripEdge

/-! Initial window polygons. These are the real inequalities underlying
the tests in Node.verify_piece in tools/window_initial.py. -/

@[expose] public section
noncomputable section
open Real Set
namespace Sharp.Windows.Strip.Potential
open Profile

def Q (y b k H A r : ℝ) := r*exp (-(b*P y k H A r))

def Line (y : ℝ) (F : Fn) (a d : ℝ) : Prop :=
  0 ≤ a ∧ ∀ x : ℝ, 0 ≤ x → (∀ t ∈ Icc 0 y, 0 < 1-x*F t) → a*x-d ≤ J y F x

def Safe (y b k H A : ℝ) (F : Fn) (r : ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → x ≤ exp (b*P y k H A r) →
    (∀ t ∈ Icc 0 y, 0 < 1-x*F t) → x*Q y b k H A r ≤ P y k H A r + J y F x

def oneTest (b t v s E a d r : ℝ) :=
  v+s*(r-t)+a*E*(1+b*s*(r-t))-r-d

def twoTest (b t v s E a d u r : ℝ) :=
  v+s*(r-t)+a*u-d-u*(t+(1-b*s*t)*(r-t))/E

end Sharp.Windows.Strip.Potential
