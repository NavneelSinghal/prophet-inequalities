module

public import ProphetSecretary.Proofs.Fixed.CopyPrices
public import ProphetSecretary.Proofs.Fixed.CopyProphet
public import ProphetSecretary.Proofs.Fixed.CopyPay
public import ProphetSecretary.Proofs.Fixed.CopyAdjustment
import Mathlib.Tactic.Ring

/-! The value of the copied policy, fix.tex:324–390. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.Copy
open Loss

theorem copy_value (F : Reduction) (h : F.base) :
    (∀ ν, F.referenceLaw ν →
      let R := restricted F.d ν 1
      F.copy - C*F.E.G.P = R.V - C*R.P - F.lossSum + F.adjustment ν) ∧
    (F.linearPlan → F.copy = F.d + F.G*F.plan.U 1 - F.lossSum + F.refund) := by
  constructor
  · intro ν hν
    have hp : F.standard := Or.inr ⟨ν,hν⟩
    have ht := telescope h (regular prices_continuous h hp) (stream_prices h hν)
    dsimp only [Reduction.adjustment]
    rw [pay h hp,pay_stream h hν,← prophet h hν,← stream_value hν,← ht]
    ring
  · intro hl
    have hp : F.standard := Or.inl hl
    have ht := telescope h (regular prices_continuous h hp) (linear_prices h hl)
    rw [pay h hp,pay_linear h hl,← ht]
    ring

end Sharp.Fixed.Copy
