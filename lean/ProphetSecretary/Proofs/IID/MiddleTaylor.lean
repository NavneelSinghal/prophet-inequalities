module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Throughout a step the same closed interval is used for one-sided
derivatives at its two endpoints and ordinary derivatives inside it. -/
@[expose] public section
noncomputable section
open Real Set
open scoped ContDiff
namespace Sharp.IID.Middle

def coeff (I : Set ℝ) (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  iteratedDerivWithin n f I x / n.factorial

@[simp] theorem coeff_zero (I : Set ℝ) (f : ℝ → ℝ) (x : ℝ) : coeff I f 0 x = f x := by
  simp [coeff]

end Sharp.IID.Middle
