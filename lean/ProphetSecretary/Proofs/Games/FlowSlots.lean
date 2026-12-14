module

public import ProphetSecretary.Proofs.Games.FlowLimit
import Mathlib.Tactic.Positivity

/-! The two directions of the slot comparison, ps/at.tex line 47. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal Classical
namespace Sharp.PS.Flow

variable {G : Game} {ν : Law} {B K : ℝ}

theorem online (hf : FiniteReverse) (h : G.bounded B) (hb : G.bonus = 0)
    (hν : positiveMarks ν B) (hK : B + G.J ≤ K) : Slots.online_bound G ν K := by
  intro m N hm hN
  have hk := (add_nonneg h.1 h.2.1).trans hK
  have hγ : 0 ≤ ν.real univ := measureReal_nonneg
  rw [abs_sub_le_iff]
  constructor
  · refine (sub_le_iff_le_add'.mpr (Slots.forward h hν hb hK hm N)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hk
    exact (le_add_of_nonneg_left (Slots.additional_nonneg N (ν.real univ/m))).trans
      (Slots.total_error_le hm hN hγ)
  · refine (sub_le_iff_le_add'.mpr (reverse hf h hb hν hm hN)).trans ?_
    unfold Slots.error
    exact mul_le_mul_of_nonneg_right hK (by positivity)

end Sharp.PS.Flow
