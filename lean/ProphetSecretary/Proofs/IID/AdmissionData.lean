module

public import ProphetSecretary.Proofs.IID.Criterion
public import ProphetSecretary.Proofs.IID.Localization

/-! Admission schedules for the common and two-cutoff rules for one constant and IID draws.
The rank limits b and a are measured at elapsed time. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.IID.Admission
open Ranked

structure Rule where
  b : ℝ → ℝ
  a : ℝ → ℝ
  h : ℝ

namespace Rule
variable (r : Rule)

structure Valid (l : ℝ) : Prop where
  h_mem : r.h ∈ Icc 0 1
  bm : Measurable r.b
  am : Measurable r.a
  b_mem : ∀ t ∈ Icc (0:ℝ) 1, r.b t ∈ Icc 0 l
  a_mem : ∀ t ∈ Icc (0:ℝ) 1, r.a t ∈ Icc 0 l

def policy : Policy := fun _ E e =>
  if source e = 1 then r.h ≤ e.1 else
    amount e ≤ if ∃ v ∈ E, source v = 1 then r.a e.1 else r.b e.1

def Φ (t : ℝ) := exp (-(∫ x in (0:ℝ)..t, r.b x))
def survive (s t : ℝ) := r.Φ s * exp (-(∫ x in s..t, r.a x))
def rejected (t : ℝ) := ∫ s in (0:ℝ)..min t r.h, r.survive s t
def anchor := ∫ t in r.h..1, r.Φ t

def region (s t : ℝ) := {p : ℝ × ℝ | p.1 < t ∧ p.2 ≤ if s < p.1 then r.a p.1 else r.b p.1}
def clear (s t : ℝ) (w : Batch) := ∀ p ∈ cloud w, p ∉ r.region s t

def density (θ S : ℝ → ℝ) (v : ℝ) :=
  (∫ t in θ v..1, (1-t)*r.Φ t) + ∫ t in S v..1, r.rejected t

structure Times (l : ℝ) (θ S : ℝ → ℝ) : Prop where
  θ_mem : ∀ v ∈ Icc 0 l, θ v ∈ Icc (0:ℝ) 1
  S_mem : ∀ v ∈ Icc 0 l, S v ∈ Icc (0:ℝ) 1
  bef : ∀ t ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo 0 l, (v ≤ r.b t ↔ θ v ≤ t)
  aft : ∀ t ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo 0 l, (v ≤ r.a t ↔ S v ≤ t)

end Rule

end Sharp.IID.Admission
