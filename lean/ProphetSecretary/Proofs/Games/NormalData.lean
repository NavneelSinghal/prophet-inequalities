module

public import ProphetSecretary.Proofs.Games.NormalUnits
public import ProphetSecretary.Proofs.Games.FloorLabel

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Normalize
open Game
variable {G : Game} {B x b u : ℝ} {F : Game} {j : ℕ} {μ : Law}

def ordinary (G : Game) := G.without 1

def levels (G : Game) :=
  {x : ℝ | 0 < x ∧ ∃ j ∈ (ordinary G).indices, supports (G.marks j) x}

def atom (G : Game) (a : ℝ) :=
  (∫ x in Iic a, x ∂G.law 0) / (G.law 0).real (Iic a)

def collapse (G : Game) (a : ℝ) := G.change 0 (Floor.reset (G.law 0) a (atom G a))

structure Ready (G : Game) (d : ℝ) : Prop where
  ext : G.Extremal
  unit : G.J = 1
  finite : G.finiteCount
  bound : G.bounded G.V
  active : 0 ∈ G.active
  pos : 0 < d
  low : ∀ᵐ x ∂G.law 0, d ≤ x
  near : ∀ x > d, 0 < G.law 0 (Iic x)
  fail : ∀ i ∈ (ordinary G).active, 0 < G.law i (Iic 0)

end Sharp.PS.Normalize
