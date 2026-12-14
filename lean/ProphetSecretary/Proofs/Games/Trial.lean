module

public import ProphetSecretary.Proofs.Games.FlowState
public import ProphetSecretary.Proofs.Games.NextStep

/-! A test clock in a finite game. Its reward is a function of the pending
labels and remaining time, paid only if no earlier offer was taken.
We separate clocks before and after the first actual observation. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Trial
open Flow Next

abbrev Field := State → ℝ → ℝ

def seen (S : State) (E : Set Event) (t : ℝ) : State :=
  S.filter (fun i => ∀ e ∈ E, e.1 < t → source e ≠ i+1)

def drop (S : State) (j : ℕ) : State := S.filter fun i => i+1 ≠ j

def alive (p : Field) (S : State) (s : ℝ) (E : Set Event) (t : ℝ) : Prop :=
  ∀ e ∈ E, e.1 < t →
    amount e ≤ p (drop (seen S E e.1) (source e)) (s*(1-e.1))

def reward (p f : Field) (S : State) (s : ℝ) (E : Set Event) (t : ℝ) :=
  if alive p S s E t then f (seen S E t) (s*(1-t)) else 0

def test (p f : Field) (S : State) (s : ℝ) (E : Set Event) :=
  ∫ t, reward p f S s E t ∂uniform

def late (p f : Field) (S : State) (s : ℝ) (E : Set Event) :=
  ∫ t, if ∃ e ∈ E, e.1 < t then reward p f S s E t else 0 ∂uniform

def expTest (G : Game) (p f : Field) (S : State) (s : ℝ) :=
  ∫ w, test p f S s (offers (G.subset S s) w) ∂Next.law (G.subset S s)

end Sharp.PS.Trial
