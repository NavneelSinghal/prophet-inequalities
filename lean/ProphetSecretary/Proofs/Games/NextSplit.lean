module

public import ProphetSecretary.Proofs.Games.NextLaw

/-! First arrival decomposition in the finite stopping recursion. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Next
open Game

abbrev Test := Set Event → ℝ≥0∞
def Obs (G : Game) (f : Test) := Measurable (fun w : Draw => f (offers G w))

def point (j : ℕ) (p : ℝ × ℝ) : Event := (p.1,j,p.2)
def firstTerm (f : Test) (E : Set Event) (e : Event) :=
  if ∀ a ∈ E, e.1 ≤ a.1 then f E else 0
def labelTerm (G : Game) (f : Test) (i : ℕ) (w : Draw) :=
  firstTerm f (offers G w) (point (i+1) (w.1 i))
def streamTerm (G : Game) (f : Test) (w : Draw) :=
  ∑ i ∈ Finset.range w.2.1, firstTerm f (offers G w) (point 0 (w.2.2 i))
def onAfter (G : Game) (f : Test) (e : Event) :=
  ∫⁻ w in afterLabels G e.1 ×ˢ afterBatch e.1, f (insert e (offers G w)) ∂law G
def earliestPart (G : Game) (f : Test) (j : ℕ) :=
  ∫⁻ p, onAfter (G.without j) f (point j p) ∂uniform.prod (G.marks j)

end Sharp.PS.Next
