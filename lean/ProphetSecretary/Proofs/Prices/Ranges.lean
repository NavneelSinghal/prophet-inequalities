module

public import ProphetSecretary.Prices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Prices

/-! Bounds used to initialize the five-dimensional search in ran-num.tex. -/

theorem T₀_eq {l : ℝ} (hl : 0 < l) : T₀ l = (1 - exp (-l)) / l := by
  unfold T₀
  rw [intervalIntegral.integral_comp_mul_left exp (neg_ne_zero.mpr hl.ne'),
    mul_zero, mul_one, integral_exp, exp_zero, smul_eq_mul]
  ring

theorem T₀_antitone : Antitone T₀ := by
  intro l k hlk
  apply intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  exact fun _ hx => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hlk) hx.1)

/-- At the endpoint the error after nine terms is already below the
margin in the paper. We use both sides to estimate T₀ as well as w. -/
theorem exp_endpoint : exp (-0.65) ∈ Ioo (0.52204 : ℝ) 0.52225 := by
  have he := abs_le.mp (Real.exp_bound (x := -0.65) (by norm_num) (n := 9) (by decide))
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  constructor <;> linarith

theorem T₀_lower {l : ℝ} (hl : l ≤ 0.65) : 0.735 < T₀ l := by
  refine lt_of_lt_of_le ?_ (T₀_antitone hl)
  rw [T₀_eq (by norm_num)]
  rw [lt_div_iff₀ (by norm_num)]
  linarith [exp_endpoint.2]

namespace Data

variable {u : Data}
theorem q_pos (u : Data) : 0 < u.q := exp_pos _
theorem ranges.l_pos (h : u.ranges) : 0 < u.l := by linarith [h.1.1]
theorem ranges.g_pos (h : u.ranges) : 0 < u.g := by linarith [h.2.1.1]
theorem ranges.g_lt_one (h : u.ranges) : u.g < 1 :=
  h.2.1.2.trans_lt (by norm_num [high])
theorem ranges.T_pos (h : u.ranges) : 0 < T₀ u.l :=
  lt_trans (by norm_num) (T₀_lower h.1.2)
theorem ranges.da (h : u.ranges) : u.d < u.a := h.2.2.1
theorem ranges.ab (h : u.ranges) : u.a < u.b := h.2.2.2.1
theorem ranges.r (h : u.ranges) : u.r ∈ Ioc 0 u.w := h.2.2.2.2.1
theorem ranges.θ (h : u.ranges) : u.θ ∈ Ioo 0 1 := h.2.2.2.2.2.1
theorem ranges.p (h : u.ranges) : u.p ∈ Ioc 0 (1-u.θ) := h.2.2.2.2.2.2.1
theorem ranges.V (h : u.ranges) : u.V ∈ Ioc 1.3606 (u.g*(1+u.w)/(2*(1-u.g))) :=
  h.2.2.2.2.2.2.2.1
theorem ranges.bV (h : u.ranges) : u.b ≤ u.V := h.2.2.2.2.2.2.2.2.1
theorem ranges.dbV (h : u.ranges) : u.db+1/2 ≤ u.V := h.2.2.2.2.2.2.2.2.2.1
theorem ranges.gq (h : u.ranges) : u.g*u.q ≤ u.d := h.2.2.2.2.2.2.2.2.2.2.1
theorem ranges.σd (h : u.ranges) : u.σ u.d ≤ u.g := h.2.2.2.2.2.2.2.2.2.2.2.1
theorem ranges.σb (h : u.ranges) : u.σ u.b ≤ 1 := h.2.2.2.2.2.2.2.2.2.2.2.2
theorem ranges.d_pos (h : u.ranges) : 0 < u.d := (mul_pos h.g_pos u.q_pos).trans_le h.gq
theorem ranges.a_pos (h : u.ranges) : 0 < u.a := h.d_pos.trans h.da
theorem ranges.b_pos (h : u.ranges) : 0 < u.b := h.a_pos.trans h.ab
theorem ranges.db_bounds (h : u.ranges) : u.db ∈ Ioo u.d u.b := by
  unfold db
  constructor <;> nlinarith [h.θ.1, h.θ.2, h.da.trans h.ab]
theorem ranges.w_pos (h : u.ranges) : 0 < u.w := h.r.1.trans_le h.r.2
theorem ranges.z_nonneg (h : u.ranges) : 0 ≤ u.z := sub_nonneg.mpr h.r.2
theorem ranges.z_lt_w (h : u.ranges) : u.z < u.w := sub_lt_self _ h.r.1
theorem ranges.w_lt (h : u.ranges) : u.w < 0.47796 := by
  have hq : 0.52204 < u.q := exp_endpoint.1.trans_le (Real.exp_le_exp.mpr (neg_le_neg h.1.2))
  unfold w
  linarith
theorem ranges.V_le (h : u.ranges) : u.V ≤ 1.93 := by
  refine h.V.2.trans ((div_le_iff₀ (mul_pos (by norm_num) (sub_pos.mpr h.g_lt_one))).mpr ?_)
  have hg := h.2.1.2
  unfold high at hg
  linarith [mul_le_mul_of_nonneg_left h.w_lt.le h.g_pos.le]
theorem ranges.I_nonneg (h : u.ranges) (s : u.scalars) : 0 ≤ u.I :=
  le_trans (div_nonneg (mul_nonneg h.T_pos.le (sq_nonneg _)) (by norm_num)) s.1.1

theorem ranges.initial_box (h : u.ranges) :
    u.w ∈ Icc 0 0.47796 ∧ u.d ∈ Icc (0.72*(1-0.47796)) 1.93 ∧
    u.a-u.d ∈ Icc 0 1.93 ∧ u.b-u.a ∈ Icc 0 1.93 ∧ u.θ ∈ Icc 0 1 := by
  have hb := h.bV.trans h.V_le
  have hd : 0.72*(1-0.47796) ≤ u.d := by
    refine le_trans ?_ h.gq
    have hw := h.w_lt
    unfold w at hw
    exact mul_le_mul h.2.1.1 (by linarith) (by norm_num) h.g_pos.le
  exact ⟨⟨h.w_pos.le,h.w_lt.le⟩, ⟨hd,(h.da.trans h.ab).le.trans hb⟩,
    ⟨sub_nonneg.mpr h.da.le, by linarith [h.ab, h.d_pos]⟩,
    ⟨sub_nonneg.mpr h.ab.le, by linarith [h.a_pos]⟩, h.θ.1.le, h.θ.2.le⟩

end Data
end Sharp.Prices
