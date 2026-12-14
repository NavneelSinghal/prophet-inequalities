module

public import ProphetSecretary.Proofs.Fixed.RankFinal

/-! The numerical comparisons use this proposition without importing
the game-theoretic reduction, which also depends on the window bounds. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Fixed.Discrete
open Loss

def DirectCheck : Prop :=
  ∀ l a G : ℝ, directRange l a → G ∈ Icc 1 (1+l*cap l a 0) →
    ∃ D : Fn, Windows.steps D ∧ (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ D x) ∧
      (∀ k ∈ Ioc 0 l, ∃ t, debit l a G k D t) ∧ 0.000001 < direct l a D

end Sharp.Fixed.Discrete
