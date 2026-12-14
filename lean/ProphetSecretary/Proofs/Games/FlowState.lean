module

public import ProphetSecretary.Proofs.Games.Flow
public import ProphetSecretary.Proofs.Games.SlotsEstimate

/-! States for the comparison of slot and stream values. Time s denotes
the remaining fraction. Every slot or background label is still pending
with probability s, independently of the others. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Flow
open Game

abbrev State := Finset ℕ
def weight (A S : State) (s : ℝ) := s^S.card * (1-s)^(A.card-S.card)
def drift (f : State → ℝ) (S : State) (s : ℝ) := ∑ i ∈ S, (f (S.erase i) - f S)/s
def average (A : State) (f : State → ℝ → ℝ) (s : ℝ) :=
  ∑ S ∈ A.powerset, weight A S s * f S s
def back (N : ℕ) (S : State) := (S.filter fun i => N ≤ i).image (fun i => i-N)
def pending (N : ℕ) (S : State) := (S.filter fun i => i < N).card
def charge (N : ℕ) (θ : ℝ) (S : State) (s : ℝ) :=
  max ((1-exp (-θ)) * (pending N S : ℝ) / s - N*θ) 0 +
    ((pending N S : ℝ) / s) * (θ^2/2)
def right (G : Game) (ν : Law) (m N : ℕ) :=
  G.addStream (ENNReal.ofReal ((N:ℝ)/m) • ν)
def difference (G : Game) (ν : Law) (m N : ℕ) (S : State) (s : ℝ) :=
  continuation (G.slots m N ν) S s - continuation (right G ν m N) (back N S) s
def deficit (G : Game) (ν : Law) (m N : ℕ) (S : State) (s : ℝ) :=
  pos (difference G ν m N S s)

end Sharp.PS.Flow
