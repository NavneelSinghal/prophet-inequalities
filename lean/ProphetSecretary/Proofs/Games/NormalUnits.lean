module

public import ProphetSecretary.Proofs.Games.FlowEquation
public import ProphetSecretary.Proofs.Games.FloorData

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Normalize
open Game
variable {G : Game} {B x b u : ℝ} {F : Game} {j : ℕ} {μ : Law}

/-- Change units and put label i at index zero. -/
def units (G : Game) (i : ℕ) (k : ℝ) : Game :=
  {G with active := (Equiv.swap 0 i) ⁻¹' G.active,
          law := fun j => (G.law (Equiv.swap 0 i j)).map (fun x => k*x),
          J := k*G.J, ν := G.ν.map (fun x => k*x)}

end Sharp.PS.Normalize
