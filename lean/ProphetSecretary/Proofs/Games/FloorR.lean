module

public import ProphetSecretary.Proofs.Games.CalLabelR

/-! Bounds and measurability for the probability of taking a trial mark. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Floor
open Game

variable {G : Game} {μ : Law}

theorem R_nonneg (G : Game) (j : ℕ) (x : ℝ) : 0 ≤ G.R j x := by
  refine integral_nonneg fun w => intervalIntegral.integral_nonneg zero_le_one fun _ _ => ?_
  unfold ind
  split <;> simp

theorem R_le_one (h : G.Extremal) (j : ℕ) (x : ℝ) : G.R j x ≤ 1 := by
  obtain ⟨B,hB⟩ := h.1.1
  have := sample_prob hB
  apply (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
  rw [Cal.R_lintegral hB h.1.2.1,ENNReal.ofReal_one]
  refine le_trans (b:=∫⁻ _ : ℝ, ∫⁻ _ : Sample, (1:ℝ≥0∞) ∂G.sample ∂uniform) ?_ (by simp)
  exact lintegral_mono fun _ => lintegral_mono fun _ => by split <;> simp

theorem R_meas (h : G.Extremal) (j : ℕ) : Measurable (G.R j) := by
  obtain ⟨B,hB⟩ := h.1.1
  suffices Monotone (G.R j) from this.measurable
  intro x y hxy
  apply (ENNReal.ofReal_le_ofReal_iff (R_nonneg _ _ _)).mp
  rw [Cal.R_lintegral hB h.1.2.1,Cal.R_lintegral hB h.1.2.1]
  refine lintegral_mono fun t => lintegral_mono fun w => ?_
  split
  next hw => exact le_of_eq (ite_eq_left ⟨hw.1,hw.2.trans_le hxy⟩).symm
  exact zero_le

theorem xR_integrable (h : G.Extremal) (j : ℕ) (hn : 0 ≤ᵐ[μ] (id : ℝ → ℝ))
    (hi : Integrable id μ) : Integrable (fun x => x * G.R j x) μ := by
  refine hi.mono' (measurable_id.mul (R_meas h j)).aestronglyMeasurable ?_
  filter_upwards [hn] with x hx
  change 0 ≤ x at hx
  rw [norm_eq_abs,abs_of_nonneg (mul_nonneg hx (R_nonneg _ _ _))]
  exact mul_le_of_le_one_right hx (R_le_one h j x)

end Sharp.PS.Floor
