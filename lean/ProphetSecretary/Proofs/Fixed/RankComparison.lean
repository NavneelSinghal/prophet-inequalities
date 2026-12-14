module

public import ProphetSecretary.Proofs.Fixed.RankDebit
public import ProphetSecretary.Proofs.Fixed.CopyValue
public import ProphetSecretary.Proofs.Fixed.Information
public import ProphetSecretary.Proofs.Fixed.GainIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.Rank
open Loss
variable {F : Reduction} {φ : Fn} {z t : ℝ}
variable {D : Fn}

/-- Proposition fix:direct. The debit inequality and the rank comparison
already include the needed restrictions on the schedule, so this step
works on the full range where those inequalities hold. -/
theorem comparison (hfirst : Gain.FirstOffer) (h : F.base) (hp : F.linearPlan)
    (hb : F.d < F.E.B F.labels 1) (hc : F.bounded (H F))
    (hD : Windows.steps D)
    (ht : ∀ i ∈ F.labels, ∃ t, debit F.l F.a F.G (F.E.kᵢ i) D t)
    (hv : F.copy + F.gain ≤ F.E.G.V) :
    direct F.l F.a D ≤ (F.E.G.V - 0.72263539*F.E.G.P)/F.G := by
  have hm := (affine_shape h hp).mono
  have hi := Gain.information hfirst h (Or.inl hp) hm
  have hvar : Variation F (H F) :=
    Gain.of_information F h (Or.inl hp) hb _ (mean_bounds h hc) hi (fun _ _ => hm)
  have he := loss_minus_gain h hp hc hvar hD ht
  rw [(Copy.copy_value F h).2 hp] at hv
  have hl := div_le_div_of_nonneg_right hv (scale_pos h).le
  refine (lower_bound h hp hc hD).trans ?_
  unfold cplus
  simp only [div_eq_mul_inv] at he hl ⊢
  linarith only [he,hl]

end Sharp.Fixed.Rank
