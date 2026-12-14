module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.RingTheory.Algebraic.Defs

/-! The two finite games. The parameter n is always the number of labels in
Family n. In cn n there are n ordinary draws and a separate deterministic label.
The same policy sees the prefix in every permutation in the secretary problem. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical Topology ENNReal

namespace Sharp

abbrev Law := Measure ℝ
def uniform : Law := volume.restrict (Ioc 0 1)
def Offer (μ : Law) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, 0 ≤ x) ∧ Integrable id μ

abbrev Family (n : ℕ) := Fin n → Law
abbrev Order (n : ℕ) := Equiv.Perm (Fin n)
abbrev Observation (n : ℕ) := Fin n × ℝ

variable {n : ℕ}

/-- An independent uniform seed suffices for internal randomization. -/
structure Rule (n : ℕ) where
  take : (k : ℕ) → (Fin k → Observation n) × Observation n × ℝ → Bool
  measurable : ∀ k, Measurable (take k)

def reward (r : Rule n) (σ : Order n) (x : Fin n → ℝ) (u : ℝ) : ℝ :=
  let obs := fun i : Fin n => (σ i, x (σ i))
  let accepts := Finset.univ.filter fun i : Fin n =>
    r.take i.val ((fun j => obs (j.castLT (j.isLt.trans i.isLt))), obs i, u)
  if h : accepts.Nonempty then x (σ (accepts.min' h)) else 0

def payoff (X : Family n) (r : Rule n) (σ : Order n) : ℝ :=
  ∫ x, ∫ u, reward r σ x u ∂uniform ∂Measure.pi X

def prophet (X : Family n) : ℝ :=
  ∫ x, sSup (insert 0 (range x)) ∂Measure.pi X

def Valid (X : Family n) : Prop := 0 < n ∧ (∀ i, Offer (X i)) ∧ 0 < prophet X

def secretary (X : Family n) : ℝ :=
  ⨆ r : Rule n, (∑ σ : Order n, payoff X r σ) / (Fintype.card (Order n) : ℝ)

def freeOrder (X : Family n) : ℝ :=
  ⨆ σ : Order n, ⨆ r : Rule n, payoff X r σ

/-- Bellman continuation value for a given pending set, in the random order game. -/
def bellman (X : Family n) (S : Finset (Fin n)) : ℝ :=
  (∑ i : S, ∫ y, max y (bellman X (S.erase i)) ∂X i) / S.card
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem i.property

def psAt (n : ℕ) := sInf {z : ℝ | ∃ X : Family n, Valid X ∧ z = secretary X / prophet X}
def c := sInf {z : ℝ | ∃ n : ℕ, 0 < n ∧ z = psAt n}

def anchored (n : ℕ) (d : ℝ) (μ : Law) : Family (n+1) :=
  Fin.cases (Measure.dirac d) (fun _ => μ)

def cn (n : ℕ) := sInf {z : ℝ | ∃ (d : ℝ) (μ : Law), 0 ≤ d ∧ Offer μ ∧
  0 < prophet (anchored n d μ) ∧ z = secretary (anchored n d μ) / prophet (anchored n d μ)}
def C := sInf {z : ℝ | ∃ n : ℕ, 0 < n ∧ z = cn n}

def freeConstant := sInf {z : ℝ | ∃ (n : ℕ) (X : Family n), Valid X ∧ z = freeOrder X / prophet X}
def iidConstant := sInf {z : ℝ | ∃ (n : ℕ) (X : Family n), Valid X ∧
  (∀ i j, X i = X j) ∧ z = freeOrder X / prophet X}

def pos (x : ℝ) := max x 0
def quantile (μ : Law) (u : ℝ) := sInf {x : ℝ | 0 ≤ x ∧ u ≤ μ.real (Iic x)}
def prob {α : Type} [MeasurableSpace α] (μ : Measure α) (p : α → Prop) : ℝ :=
  μ.real {x | p x}
def ind (p : Prop) : ℝ := if p then 1 else 0

end Sharp
