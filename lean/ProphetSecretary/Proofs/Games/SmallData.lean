module

public import ProphetSecretary.Proofs.Games.TrialStable
public import ProphetSecretary.Proofs.Games.SmallMean

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Small
open Game
variable {G : Game} {B x b u : ℝ} {F : Game} {j : ℕ} {μ : Law}

/-- The expected sum of the offers that can be lost when we use the
finite sample at resolution m. -/
def missing (m i : ℕ) (x : ℝ) :=
  if i < m then min x (Cut.cutoff m) else x

def labels (G : Game) (m : ℕ) :=
  ∑' i : G.active, ∫ x, missing m i x ∂G.law i

def streams (G : Game) (m : ℕ) :=
  ∫ x, min x (Cut.cutoff m) ∂G.ν

def Means (G : Game) : Prop :=
  Summable (fun i : G.active => ∫ x, x ∂G.law i) ∧ Integrable id G.ν

def reach (G : Game) (j : ℕ) (t : ℝ) := prob G.sample (G.H j t)

def loss (G : Game) (m : ℕ) := (labels G m + streams G m)/G.J

def truncated (G : Game) (m j : ℕ) (t : ℝ) :=
  prob (Cut.cut G m).sample (G.H j t)

end Sharp.PS.Small
