module

public import ProphetSecretary.Prices
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two lower bounds for the negative logarithm used to compare
ordinary excess with the integral of a label's logarithmic tail. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Prices.Density

theorem neglog_frac {u : ℝ} (hu : u ∈ Ico 0 1) : u/(1-u/2) ≤ -log (1-u) := by
  let f (z : ℝ) := -log (1-z) - z/(1-z/2)
  have hd (z : ℝ) (hz : z ∈ Icc 0 u) :
      HasDerivAt f (1/(1-z) - 1/(1-z/2)^2) z := by
    have hz' := hz.2.trans_lt hu.2
    have ha := hasDerivAt_id' z
    have h₁ := ((ha.const_sub (1:ℝ)).log (sub_pos.mpr hz').ne').neg
    have h₂ := ha.div ((ha.div_const 2).const_sub (1:ℝ)) (by dsimp; linarith)
    convert h₁.fun_sub h₂ using 1
    ring
  have hm : MonotoneOn f (Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    intro z hz
    have hz' := interior_subset hz
    rw [(hd z hz').deriv]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le
      (sub_pos.mpr (hz'.2.trans_lt hu.2)) (by nlinarith [sq_nonneg z]))
  have he := hm (left_mem_Icc.mpr hu.1) (right_mem_Icc.mpr hu.1) hu.1
  simpa [f,sub_nonneg] using he

theorem neglog_ge {u : ℝ} (hu : u ∈ Ico 0 1) : u+u^2/2 ≤ -log (1-u) := by
  refine le_trans ?_ (neglog_frac hu)
  rw [le_div_iff₀ (by linarith [hu.2] : 0 < 1-u/2)]
  linarith only [pow_nonneg hu.1 3]

end Sharp.Prices.Density
