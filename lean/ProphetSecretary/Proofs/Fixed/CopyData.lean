module

public import ProphetSecretary.Proofs.Fixed.LossStream

/-! Three terms for the value calculation in fix.tex:324–390. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.Copy
open Loss

def terminal (F : Reduction) (z : ℝ) :=
  F.survive F.labels z (F.plan.stop z) * (F.plan.stop z + if z ≤ F.a then F.d else 0)

def payment (F : Reduction) (z t : ℝ) :=
  ∑' i : F.labels, F.survive (F.labels \ {i.val}) z t *
    ∫ y in Ioi (F.threshold z t), t + y ∂F.E.G.law i

def hazard (F : Reduction) (z t : ℝ) :=
  ∑' i : F.labels, F.survive (F.labels \ {i.val}) z t * F.tail i (F.threshold z t)

def cost (F : Reduction) (φ : Fn) (z t : ℝ) :=
  hazard F z t * (t + F.threshold z t) +
    F.survive F.labels z t * (F.G * φ (F.plan.W z t) - 1)

structure Prices (F : Reduction) (φ : Fn) : Prop where
  cont : Continuous φ
  pending_cont : ContinuousOn F.plan.U unit
  spent_cont : ContinuousOn F.plan.v unit
  zero : F.d + F.G * F.plan.v 0 = 0
  cutoff : ∀ s ∈ Ioo (0:ℝ) 1, F.plan.v s ≤ 0 ↔ s ≤ F.a
  pending : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt (fun t => t * F.plan.U t)
    (s * φ (F.plan.U s) + pos (F.plan.v s)) s
  used : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt F.plan.v (φ (F.plan.v s)) s

end Sharp.Fixed.Copy
