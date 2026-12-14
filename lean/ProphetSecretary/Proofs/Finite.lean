module

public import ProphetSecretary.Proofs.Finite.Bellman

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.PS

/-- Supporting target · finiteBellman -/
theorem bellman_value (n : ℕ) (X : Family n) (h : ∀ i, Offer (X i)) :
    secretary X = bellman X Finset.univ := by
  exact Finite.secretary_eq X h

end Sharp.PS
