module

public import ProphetSecretary.Proofs.Fixed.RaisedCheck
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.CheckMoment
open Loss

/-! Scalar forms of the moments used by Prices in fixed/prelude.hpp.
The exponential moments satisfy the integration-by-parts recurrence.
The three forms of integ correspond to its type indices 0,1,2. -/

def expo (l s : ℝ) : ℕ → ℝ
  | 0 => I l s
  | n+1 => ((n+1 : ℝ) * expo l s n - s^(n+1)*exp (-l*s))/l

def integI (l s : ℝ) (j : ℕ) :=
  (s^(j+1)/(j+1 : ℝ) - expo l s j)/l
def integT (l s : ℝ) (j : ℕ) :=
  (s^(j+2)/(j+2 : ℝ) - integI l s j)/l
def integE (l s : ℝ) (j : ℕ) :=
  (integI l s j - expo l s (j+1))/l

def Up0 (l a s : ℝ) := integT l s 0 + integE l (pos (s-a)) 0
def Up1 (l a s : ℝ) :=
  integT l s 1 + integE l (pos (s-a)) 1 + a*integE l (pos (s-a)) 0

def prefU (l a s x : ℝ) := x*s^2/2 - Up0 l a s
def F (l a s x : ℝ) := x*s^3/6 - s*Up0 l a s + Up1 l a s
def pref (l a s x : ℝ) (j : ℕ) :=
  (x+u l a)*s^(j+1)/(j+1 : ℝ) - exp (l*a)*integI l s j

def prefV (l a s x b : ℝ) :=
  if s ≤ b then (1-b)*pref l a s x 0
  else pref l a s x 0 - b*pref l a b x 0 - pref l a s x 1 + pref l a b x 1

def psi (l a x t : ℝ) := t*pref l a t x 0 - pref l a t x 1
def psi2 (l a x t : ℝ) := (t^2*pref l a t x 0 + pref l a t x 2)/2 - t*pref l a t x 1

def K (l a r h c x b : ℝ) :=
  let w := pos (r-c)
  let v := pos (h-c)
  if h ≤ b then (1-b)*psi l a x v else
  pos (r-b)*psi l a x w + psi2 l a x v - psi2 l a x (pos (max r b-c)) +
    (1-h)*psi l a x v -
    (if b < w then
      (w+b)*(pref l a w x 1 - pref l a b x 1) -
      w*b*(pref l a w x 0 - pref l a b x 0) -
      (pref l a w x 2 - pref l a b x 2)
    else 0)

end Sharp.Fixed.CheckMoment
