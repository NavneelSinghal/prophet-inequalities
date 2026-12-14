module

public import ProphetSecretary.Proofs.Games.NextMax
public import ProphetSecretary.Proofs.Games.NextDensity

/-! Continuation values for a finite set of pending labels. An arrival of
source j pays the maximum of its amount and the value after rejection.
We subtract the reward for waiting to expiry when writing the integral
equation, so there is no contribution on the no-arrival event. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Flow
open Game

def phase (G : Game) (s : ℝ) := exp (G.ν.real univ * s)
def gain (μ : Law) (v : ℝ) := ∫ x, pos (x-v) ∂μ
def continuation (G : Game) (S : Finset ℕ) (s : ℝ) := G.v (S : Set ℕ) s
def income (G : Game) (S : Finset ℕ) (s : ℝ) :=
  G.J + gain G.ν (continuation G S s) +
    ∑ i ∈ S, (gain (G.law i) (continuation G (S.erase i) s)
      + continuation G (S.erase i) s - continuation G S s) / s

def contribution (G : Game) (S : Finset ℕ) (μ : Law) (t : ℝ) :=
  phase G t * t^S.card *
    (gain μ (continuation G S t) + μ.real univ * (continuation G S t - G.J*t))

def equation (G : Game) (S : Finset ℕ) (s : ℝ) :=
  phase G s * s^S.card * (continuation G S s - G.J*s) =
    (∫ t in (0:ℝ)..s, contribution G S G.ν t) +
    ∑ i ∈ S, ∫ t in (0:ℝ)..s, contribution G (S.erase i) (G.law i) t

def regular (G : Game) (B : ℝ) :=
  G.bounded B ∧ G.bonus = 0 ∧ 0 < G.J ∧ positiveMarks G.ν B

end Sharp.PS.Flow
