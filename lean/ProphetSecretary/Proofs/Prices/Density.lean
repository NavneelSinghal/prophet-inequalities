module

public import ProphetSecretary.Proofs.Prices.Ranges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Prices

/-! ran-num.tex, Integrating the price estimates.

Use the single measurable time σ. The lower bounds below only need
s₀ ≤ σ(x) on the cell. This also handles a zero left endpoint for a
time bound without having to concatenate step functions. -/

namespace Data
variable {u : Data}

theorem σ_nonneg (u : Data) (x : ℝ) : 0 ≤ u.σ x := by
  have := u.q_pos
  unfold σ pos
  positivity

theorem σ_monotone (u : Data) : Monotone u.σ := by
  intro x y h
  have := u.q_pos
  unfold σ pos
  gcongr

theorem σ_lowerTime (u : Data) : u.lowerTime u.σ :=
  ⟨by unfold σ pos; fun_prop, fun x _ => ⟨u.σ_nonneg x, le_rfl⟩⟩

theorem measurable_density (u : Data) {s : ℝ → ℝ} (hs : Measurable s) :
    Measurable (u.density s) := by
  have hm : Measurable (fun x => u.φ x (s x)) := by
    unfold φ ind pos
    refine Measurable.ite (measurableSet_eq_fun hs measurable_const) ?_ ?_
    · exact Measurable.ite measurableSet_Iic measurable_const measurable_const
    · fun_prop
  have hn : Measurable (fun x => u.denLoss x (s x)) := by
    unfold denLoss pos
    exact Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)
  unfold density pos
  fun_prop

theorem φ_below {x : ℝ} (hx : x ≤ u.a) (s : ℝ) : u.φ x s = 1 := by
  simp [φ, ind, hx, pos]

theorem φ_bounds (h : u.ranges) {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    u.φ x s ∈ Icc 0 1 := by
  unfold φ ind
  split
  · split <;> simp
  · have := h.T_pos
    have hr : 0 ≤ pos (x-u.a)/(T₀ u.l*s) := by unfold pos; positivity
    have hb : pos (1 - pos (x-u.a)/(T₀ u.l*s)) ≤ 1 :=
      max_le (by linarith) zero_le_one
    exact ⟨sq_nonneg _, (pow_le_pow_left₀ (le_max_right _ _) hb 2).trans (by norm_num)⟩

theorem denLoss_nonneg (h : u.ranges) (hs : u.scalars) (x s : ℝ) :
    0 ≤ u.denLoss x s := by
  have hN := sub_nonneg.mpr hs.2.2.2.2.1.1
  have := h.l_pos
  unfold denLoss pos
  split
  · refine add_nonneg ?_ (le_min ?_ ?_) <;> positivity
  · positivity

theorem density_bounds (h : u.ranges) (hs : u.scalars) (x : ℝ) :
    u.density u.σ x ∈ Icc 0 (u.q*(1+1/2)) := by
  have hx := u.σ_nonneg x
  have hf := φ_bounds h hx x
  have he : exp (-u.l*u.σ x) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.l_pos.le) hx)
  have he' := sub_nonneg.mpr he
  have hq := u.q_pos
  have hf' := hf.1
  unfold density pos
  constructor
  · positivity
  have hr : max (1 - u.denLoss x (u.σ x)) 0 ≤ 1 :=
    max_le (by linarith [denLoss_nonneg h hs x (u.σ x)]) zero_le_one
  have hp := (mul_le_of_le_one_left he' hf.2).trans (sub_le_self 1 (exp_pos _).le)
  exact mul_le_mul (mul_le_of_le_one_right hq.le hr)
    (add_le_add le_rfl (div_le_div_of_nonneg_right hp (by norm_num))) (by positivity) hq.le

theorem density_integrable (h : u.ranges) (hs : u.scalars) (a b : ℝ) :
    IntervalIntegrable (u.density u.σ) volume a b := by
  refine (intervalIntegrable_const (c := u.q*(1+1/2))).mono_fun
    (measurable_density u u.σ_lowerTime.1).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => by
    have hx := density_bounds h hs x
    dsimp
    rw [abs_of_nonneg hx.1,
      abs_of_nonneg (hx.1.trans hx.2)]
    exact hx.2

end Data
end Sharp.Prices
