module

public import ProphetSecretary.Proofs.IID.FinitePoissonDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal

namespace Sharp.IID.FinitePoisson

variable {n : ℕ}

theorem w_pos (n : ℕ) (v : ℝ) : 0 < w n v := exp_pos _

theorem denom_pos (hn : 2 ≤ n) : 0 < (n:ℝ)-1 :=
  sub_pos.mpr (by exact_mod_cast (show 1 < n from hn))

theorem w_anti (hn : 2 ≤ n) : StrictAnti (w n) :=
  fun _ _ h => exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg h) (denom_pos hn))

theorem density_pos (hn : 2 ≤ n) (v : ℝ) : 0 < density n v :=
  div_pos (w_pos n v) (denom_pos hn)

theorem density_continuous (n : ℕ) : Continuous (density n) :=
  ((continuous_id.neg.div_const _).rexp).div_const _

theorem w_deriv (n : ℕ) (v : ℝ) : HasDerivAt (w n) (-density n v) v := by
  convert (((hasDerivAt_id' v).neg.div_const ((n:ℝ)-1)).exp) using 1
  · rfl
  unfold density w
  simp only [Pi.neg_apply]
  ring

theorem density_integral (_hn : 2 ≤ n) {b : ℝ} (hb : 0 ≤ b) :
    (∫ v in Ioo 0 b, density n v) = 1 - w n b := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hb]
  have hd (v : ℝ) (_ : v ∈ uIcc 0 b) : HasDerivAt (fun z => -w n z) (density n v) v := by
    simpa only [neg_neg, Pi.neg_def] using (w_deriv n v).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((density_continuous n).intervalIntegrable _ _)]
  simp [w,sub_eq_add_neg,add_comm]

end Sharp.IID.FinitePoisson
