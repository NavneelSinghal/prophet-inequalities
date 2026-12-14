module

public import ProphetSecretary.Proofs.Games.Slope
public import ProphetSecretary.Proofs.Games.Refresh

/-! A finite-rate game with a single batch for the whole stream.
The change of clock after the first observation is affine in relative time. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Next
open Game

abbrev Labels := ℕ → ℝ × ℝ
abbrev Draw := Labels × Batch
def law (G : Game) : Measure Draw := (Measure.infinitePi G.clocks).prod (batchLaw G.ν)
def offers (G : Game) (w : Draw) : Set Event :=
  (fun i => ((w.1 i).1,i+1,(w.1 i).2)) '' G.active ∪ pointsOf w.2

def later (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (t+(1-t)*p.1,p.2)
def advance (t : ℝ) (a : Event) : Event := (t+(1-t)*a.1,source a,amount a)
def rest (G : Game) (e : Event) := (G.without (source e)).subset univ (1-e.1)

def afterLabels (G : Game) (t : ℝ) : Set Labels :=
  {w | ∀ i ∈ G.active, t < (w i).1}
def afterBatch (t : ℝ) : Set Batch := {b | ∀ p ∈ cloud b, t < p.1}
def shifted (G : Game) (t : ℝ) (w : Labels) : Labels :=
  fun i => if i ∈ G.active then later t (w i) else w i

end Sharp.PS.Next
