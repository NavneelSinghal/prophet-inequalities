module

public import ProphetSecretary.Proofs.Games.RaiseMax
public import ProphetSecretary.Proofs.Games.RaiseDom
public import ProphetSecretary.Proofs.Games.RaiseTrial
public import ProphetSecretary.Proofs.Games.RaiseSum
import ProphetSecretary.Proofs.Games.CalPrior

/-! Average the trial payoff of the raised label against the conditional
rival maximum. Its zero atom gives no gain. On the positive half-line
the erased-offer measures dominate the unnormalized law, so each source
can be charged its corresponding joint gain. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Raise
open Game
variable {G F : Game} {i : ℕ} {y : ℝ}

private theorem trial_nonneg (F : Game) (j : ℕ) (x : ℝ) : 0 ≤ F.A j x := by
  unfold A
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  refine integral_nonneg fun w => integral_nonneg fun t => ?_
  exact mul_nonneg (by unfold ind; split <;> simp) (le_max_right _ _)

private theorem integrated_nonneg (G : Game) (i j : ℕ) (x : ℝ) :
    0 ≤ G.integratedGain i j x := by
  rw [integratedGain,intervalIntegral.integral_of_le zero_le_one]
  exact integral_nonneg fun _ => integral_nonneg fun _ => le_max_right _ _

theorem trial_int (h : Setup G i y) (hf : (G.raised i y).bounded G.V) :
    Integrable ((G.raised i y).A (i+1)) (Z G i y) := by
  have := Z_prob h
  have hb : (G.raised i y).bonus = 0 := h.unit.1.2.1
  have hj : 0 < (G.raised i y).J := show 0 < G.J by rw [h.unit.2.1]; exact zero_lt_one
  have hc : Continuous ((G.raised i y).A (i+1)) :=
    continuous_iff_continuousAt.mpr fun x => (Cal.A_deriv hf hb hj _ x).continuousAt
  have hm : ∀ᵐ z ∂Z G i y, z ∈ Icc 0 y := (Z_ranges h).mono fun _ hz => ⟨hz.1,hz.2.le⟩
  have hi := hc.integrableOn_Icc (μ := Z G i y) (a := 0) (b := y)
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hm] at hi

theorem total (h : Setup G i y)
    (hr : (old G i y).restores (G.raised i y) (G.erased i y))
    (hf : (G.raised i y).bounded G.V) :
    G.beat i y * (∫ x, (G.raised i y).A (i+1) x ∂Z G i y) ≤
      G.trialSum (G.erased i y) (G.integratedGain i) := by
  let f := (G.raised i y).A (i+1)
  have he : (∫⁻ x, ENNReal.ofReal (f x) ∂Z G i y) =
      ∫⁻ x in Ioi 0, ENNReal.ofReal (f x) ∂Z G i y := by
    rw [← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr_ae
    filter_upwards [Z_ranges h] with x hx
    rcases hx.1.eq_or_lt with h0 | h0
    · subst x
      simp [f,(Cal.A_zero hf hr.2.1.1.2.1 (i+1)).1]
    · exact (indicator_of_mem (mem_Ioi.mpr h0) (fun x => ENNReal.ofReal (f x))).symm
  have ht (j : G.indices) : 0 ≤ ∫ x, G.integratedGain i j x ∂G.erased i y j :=
    integral_nonneg (integrated_nonneg G i j)
  rw [trialSum,← ENNReal.ofReal_le_ofReal_iff (tsum_nonneg ht),
    ENNReal.ofReal_mul h.beat.le,ofReal_integral_eq_lintegral_ofReal
      (trial_int h hf) (Eventually.of_forall (trial_nonneg _ _)),
    ENNReal.ofReal_tsum_of_nonneg ht (summable_gain h hr)]
  change ENNReal.ofReal (G.beat i y) * (∫⁻ x, ENNReal.ofReal (f x) ∂Z G i y) ≤ _
  rw [he,← smul_eq_mul,← lintegral_smul_measure]
  refine (lintegral_mono' (dominate h) (le_refl (fun x => ENNReal.ofReal (f x)))).trans ?_
  rw [lintegral_sum_measure]
  refine tsum_le_tsum fun j => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (gain_int h hr j.property)
    (Eventually.of_forall (integrated_nonneg G i j))]
  exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (trial_upper h hf j x)

end Sharp.PS.Raise
