module

public import ProphetSecretary.Proofs.Games.FlowRight
public import ProphetSecretary.Proofs.Games.FlowState
public import ProphetSecretary.Proofs.Games.SlotsComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity


@[expose] public section
noncomputable section
open MeasureTheory Set Real

namespace Sharp.PS.Flow

/-- Integrate the bound for the expected charge over the remaining time.
The change of variables u = 1 - s puts the square root in the form of
the odds integral in ps/at.tex:173. -/
theorem integrate_charge {f : ℝ → ℝ} {m N : ℕ} {B γ : ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hB : 0 ≤ B) (hγ : 0 ≤ γ) (hm : 1 ≤ m) (hN : N ≤ m)
    (hd : ∀ s ∈ Ioo (0:ℝ) 1, ∃ d, HasDerivWithinAt f d (Ici s) s ∧
      d ≤ B * ((1-exp (-(γ/m))) * √N * √((1-s)/s) + N * ((γ/m)^2/2))) :
    f 1 ≤ f 0 + Slots.error B γ m := by
  let θ := γ/(m:ℝ)
  let β := 1 - exp (-θ)
  have he : (∫ s in (0:ℝ)..1, √((1-s)/s)) = π/2 := by
    have hu := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun u : ℝ => √(u/(1-u))) 1
    simp only [sub_sub_cancel, sub_self, sub_zero] at hu
    exact hu.trans Slots.integral_sqrt_odds
  have hi := intervalIntegral.intervalIntegrable_of_integral_ne_zero
    (he.trans_ne pi_div_two_pos.ne')
  have hc : ContinuousOn (fun s : ℝ => √((1-s)/s)) (Ioo 0 1) :=
    ((continuousOn_const.sub continuousOn_id).div continuousOn_id fun _ (hs : _ ∈ Ioo (0:ℝ) 1) => hs.1.ne').sqrt
  have hi' := (hi.const_mul (β * √N)).add (intervalIntegrable_const (c := (N:ℝ)*(θ^2/2)))
  refine (integral_right (R := fun s => B * (β * √N * √((1-s)/s) + N * (θ^2/2)))
    hf (continuousOn_const.mul
    ((continuousOn_const.mul hc).add continuousOn_const)) (hi'.const_mul B) hd).trans ?_
  refine add_le_add le_rfl ?_
  rw [intervalIntegral.integral_const_mul, Slots.error]
  apply mul_le_mul_of_nonneg_left _ hB
  rw [intervalIntegral.integral_add (hi.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, he, intervalIntegral.integral_const, sub_zero,
    one_smul]
  have hm' : (0:ℝ) < m := by positivity
  have hθ : 0 ≤ θ := div_nonneg hγ hm'.le
  have hb : β ≤ θ := by unfold β; linarith [add_one_le_exp (-θ)]
  have hn : (N:ℝ) ≤ m := by exact_mod_cast hN
  apply add_le_add
  · calc
      _ ≤ θ * √m * (π/2) := by gcongr
      _ = _ := by
        unfold θ
        have hsq := sqrt_pos_of_pos hm'
        field_simp
        rw [sq_sqrt hm'.le]

  · calc
      _ ≤ m * (θ^2/2) := by gcongr
      _ = _ := by unfold θ; field_simp

end Sharp.PS.Flow
