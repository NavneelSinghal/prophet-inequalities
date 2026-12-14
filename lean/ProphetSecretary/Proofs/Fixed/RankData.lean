module

public import ProphetSecretary.Proofs.Fixed.CopyData
public import ProphetSecretary.Proofs.Fixed.CopyTotal

/-! Ranks are measured from the largest ordinary mark down. The
unnormalized amount is useful for comparisons with the original game. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.Rank
open Loss

def mark (F : Reduction) (ρ : ℝ) := quantile (normalize F.logTotal) (1-ρ/F.l)

def x (F : Reduction) (ρ : ℝ) := F.normalizeMark (mark F ρ)

def cplus : ℝ := 0.72263539

def entry (l a : ℝ) (D : Fn) (ρ y : ℝ) :=
  correction l a ρ y + cplus * success ρ * y - D y

def lower (l a : ℝ) (D : Fn) (ρ : ℝ) :=
  ⨅ y : Icc (0:ℝ) 1, entry l a D ρ y.val

def H (F : Reduction) := cap F.l F.a 0

def tangent (F : Reduction) (t : ℕ → Tangent) (i : ℕ) :=
  (t i).line F.l F.a (H F) F.G (F.E.kᵢ i) false

def Variation (F : Reduction) (A : ℝ) :=
  0 < F.Lavg A ∧
  F.E.q / (2*F.Lavg A) * (∑' i : F.labels, F.z i * (1-F.z i) * F.Δ i ^ 2) ≤ F.gain ∧
  ∀ i ∈ F.labels, F.E.odds i * (F.e i + F.a/2) ≤ F.Δ i

end Sharp.Fixed.Rank
