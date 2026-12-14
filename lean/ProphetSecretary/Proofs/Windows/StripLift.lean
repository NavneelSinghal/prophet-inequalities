module

public import ProphetSecretary.Proofs.Windows.StripRowCost
import Mathlib.Tactic.Linarith

/-! The integer recurrence subtracts a constant times the probability
at every step. Add this constant to all charge ordinates. This leaves
every slope inequality unchanged. The new charge enters the cost test. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.Strip
open StripChord WeightsMesh StripDP

def Input.shift (p : Input) (δ : ℤ) := {p with charge := fun i => p.charge i + δ}

variable {p : Input} {r : Row}

theorem MeshProof.shift (h : MeshProof p r) (δ : ℤ) : MeshProof (p.shift δ) r := by
  refine ⟨h.range,h.nodes,h.cells,h.minima,?_⟩
  have hc := h.charge
  simpa only [Input.chargeOK,Input.shift,add_sub_add_right_eq_sub] using hc

theorem Input.shift_value (p : Input) (r : Row) (δ : ℤ) (i : ℕ) :
    ((p.shift δ).full r).p.ℓ (LogCost.x i) =
      (p.full r).p.ℓ (LogCost.x i) + (δ:ℝ)/S := by
  have he (u : Input) : (u.full r).p.ℓ (LogCost.x i) = scaled u.charge i := by
    have ht : (chargeGrid (u.test r)).t i = LogCost.x i := by norm_num [chargeGrid,Test.t,LogCost.x]
    rw [← ht]
    exact u.ell r i
  rw [he,he]
  simp [scaled,shift,add_div]

end Sharp.Windows.Strip
