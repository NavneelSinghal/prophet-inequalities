module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Ring

/-! The logarithmic charge of the 22 affine pieces in `Charge::finish`. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set

namespace Sharp.Windows.Strip.LogCost

def x (j : ℕ) : ℝ := j / 22

def a (r : ℝ) := (1 - log r) * r

def b (r : ℝ) := (1 - 2 * log r) * r^2 / 4

variable {ℓ : ℝ → ℝ} {l u k m : ℝ}

private lemma integrable (hlu : l ≤ u) (h : ∀ r ∈ Icc l u, ℓ r = k + m*r) :
    IntervalIntegrable (fun r => -log r * ℓ r) volume l u := by
  apply intervalIntegral.intervalIntegrable_log'.neg.mul_continuousOn
  rw [uIcc_of_le hlu]
  exact (continuous_const.add (continuous_const.mul continuous_id')).continuousOn.congr
    (fun r hr => h r hr)

/-- Writing the primitive in terms of `r * log r` gives continuity even at
the first knot, where the derivative of the primitive need not exist. -/
theorem cell (hl : 0 ≤ l) (hlu : l ≤ u) (h : ∀ r ∈ Icc l u, ℓ r = k + m*r) :
    (∫ r in l..u, -log r * ℓ r) = k * (a u - a l) + m * (b u - b l) := by
  let F (r : ℝ) := k * (r - r*log r) + m * ((r - 2*(r*log r))*r/4)
  have hc : Continuous F := by unfold F; fun_prop
  have hd : ∀ r ∈ Ioo l u, HasDerivAt F (-log r * ℓ r) r := by
    intro r hr
    have ht := hasDerivAt_mul_log (hl.trans_lt hr.1).ne'
    have hi := hasDerivAt_id' r
    rw [h r (Ioo_subset_Icc_self hr)]
    convert ((hi.sub ht).const_mul k).add
      ((((hi.sub (ht.const_mul 2)).mul hi).div_const 4).const_mul m) using 1
    simp only [Pi.sub_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlu hc.continuousOn hd
    (integrable hlu h)]
  unfold F a b
  ring

theorem integral_eq_sum {k slope : ℕ → ℝ}
    (h : ∀ j < 22, ∀ r ∈ Icc (x j) (x (j+1)), ℓ r = k j + slope j * r) :
    (∫ r in (0:ℝ)..1, -log r * ℓ r) =
      ∑ j ∈ Finset.range 22,
        (k j * (a (x (j+1)) - a (x j)) + slope j * (b (x (j+1)) - b (x j))) := by
  have hm (j : ℕ) : x j ≤ x (j+1) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ j)) (by norm_num)
  have hs := intervalIntegral.sum_integral_adjacent_intervals (a := x) (n := 22)
    (fun j hj => integrable (hm j) (h j hj))
  rw [show x 0 = 0 by norm_num [x], show x 22 = 1 by norm_num [x]] at hs
  rw [← hs]
  exact Finset.sum_congr rfl fun j hj =>
    cell (by unfold x; positivity) (hm j) (h j (Finset.mem_range.mp hj))

end Sharp.Windows.Strip.LogCost
