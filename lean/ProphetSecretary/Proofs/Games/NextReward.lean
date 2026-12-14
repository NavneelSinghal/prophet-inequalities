module

public import ProphetSecretary.Proofs.Games.NextCard
public import ProphetSecretary.Proofs.Games.NextAfter

/-! Finite stopping recursion with a bound on the error after n events. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Next
open Game

def reward (G : Game) (r : Policy) (u : ℝ) : Test :=
  fun E => ENNReal.ofReal (G.score (first (eligible r u E)))

def allowance (K : ℝ) (n : ℕ) : Test :=
  fun E => if n < E.ncard then ENNReal.ofReal K else 0

def upper (G : Game) (K : ℝ) (n : ℕ) : Test :=
  fun E => reward G G.optimal 0 E + allowance K n E

def mean (G : Game) (f : Test) := ∫⁻ w, f (offers G w) ∂law G

end Sharp.PS.Next
