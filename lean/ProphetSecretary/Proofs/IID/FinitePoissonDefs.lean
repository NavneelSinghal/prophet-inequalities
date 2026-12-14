module

public import ProphetSecretary.Proofs.IID.PoissonReduction
public import ProphetSecretary.Proofs.IID.Reduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal

namespace Sharp.IID.FinitePoisson
open Sharp.IID.Finite
open scoped Ranked

/-- Survival of one finite rank above the transformed cutoff. -/
def w (n : ℕ) (v : ℝ) := exp (-v / ((n:ℝ)-1))

def density (n : ℕ) (v : ℝ) := w n v / ((n:ℝ)-1)

/-- The finite reward y at a given transformed rank and its law. -/
structure Transform (n : ℕ) (d : ℝ) (μ : Law) (I : Ranked) (y : ℝ → ℝ) : Prop where
  meas : Measurable y
  law : (I.weighted (density n)).map y = μ.restrict (Ioi d)
  ord : ∀ᵐ v ∂I.ranks, I.x v = (n:ℝ)*density n v*y v
  det : I.d = w n I.rate*d

/-- At the Poisson threshold c, choose the corresponding cutoff b on the
transformed rank axis. A single finite draw has the option to apply the
same cutoff, whatever continuation value z it faces. -/
def OneStep (n : ℕ) (μ : Law) (I : Ranked) : Prop :=
  ∀ c : ℝ, ∃ b ∈ Icc 0 I.rate, ∀ z : ℝ, 0 ≤ z →
    (∫ v, pos (I.x v - c) ∂I.ranks) + b*c ≤ (n:ℝ)*(step μ z - w n b*z)

/-- Comparison for nondegenerate reduced inputs. -/
def Interior (n : ℕ) : Prop :=
  ∀ (d : ℝ) (μ : Law), 0 ≤ d → Offer μ → (∀ᵐ x ∂μ, x = 0 ∨ d < x) →
    0 < μ (Ioi d) → μ (Ioi d) < 1 → CP * P μ d n ≤ U μ d n

end Sharp.IID.FinitePoisson
