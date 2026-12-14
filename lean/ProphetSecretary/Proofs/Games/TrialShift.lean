module

public import ProphetSecretary.Proofs.Games.TrialChange

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Trial
open Flow Next
variable {G : Game} {B K s : ℝ} {S : State} {p f : Field}

/-- The perturbed measure is recorded by an equality of positive measures.
It covers mixing a label, adding points, and removing points. -/
structure Shift (G F : Game) (j : ℕ) (μ ν : Law) (ε : ℝ) : Prop where
  active : F.active = G.active
  running : F.J = G.J
  labels : ∀ i, i+1 ≠ j → F.law i = G.law i
  stream : j ≠ 0 → F.ν = G.ν
  marks : F.marks j + ENNReal.ofReal ε • ν = G.marks j + ENNReal.ofReal ε • μ

def delta (μ ν : Law) (v : ℝ) := gain μ v - gain ν v

def charge (μ ν : Law) (ε v : ℝ) := ε * delta μ ν v

def budget (μ ν : Law) := (∫ x, |x| ∂μ) + (∫ x, |x| ∂ν)

def rounded (μ : Law) (n : ℕ) := μ.map (Cut.rnd n)

end Sharp.PS.Trial
