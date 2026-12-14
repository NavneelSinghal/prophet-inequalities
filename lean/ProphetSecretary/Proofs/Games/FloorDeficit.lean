module

public import ProphetSecretary.Proofs.Games.FloorData
import Mathlib.Tactic.Linarith

/-! On outcomes with maximum at most y, the shortfall from b is at
least b/4. Integrate this bound over all outcomes with maximum at most b. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal Classical Sharp.Cloud
namespace Sharp.PS.Floor
open Game

theorem mean_deficit {G : Game} {b y : ℝ} (h : G.Extremal) (hy : y ≤ 3*b/4) (hb : 0 < b) :
    m G b + (b/4) * p G y ≤ b * p G b := by
  obtain ⟨B,hB⟩ := h.1.1
  have := sample_prob hB
  have hm (x : ℝ) : MeasurableSet {w | G.M w ≤ x} :=
    measurableSet_le G.measurable_M measurable_const
  have hi := (integrable_M hB).indicator (hm b)
  have hj := (integrable_const (μ := G.sample) (b/4)).indicator (hm y)
  have hk := (integrable_const (μ := G.sample) b).indicator (hm b)
  have hl := integral_mono (hi.add hj) hk (by
    intro w
    simp only [Pi.add_apply,Set.indicator,mem_ofPred_eq]
    split_ifs <;> linarith)
  simp only [Pi.add_def] at hl
  rw [integral_add hi hj,integral_indicator (hm b),integral_indicator (hm y),
    integral_indicator (hm b),setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul] at hl
  rw [mul_comm (b/4),mul_comm b (p G b)]
  exact hl

end Sharp.PS.Floor
