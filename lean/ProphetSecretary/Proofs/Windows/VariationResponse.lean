module

public import ProphetSecretary.Proofs.Windows.VariationScale

/-! Limit equations for terminal perturbations of the cut. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Variation
open Percentile

variable {ρ G w z : Fn} {M t c a b x y : ℝ} {u v : Cut}

def adj (ρ G : Fn) (t : ℝ) (u : Cut) (D : Fn) (x : ℝ) :=
  1 + ∫ z in t..x, integrand ρ (deriv G) u D z

lemma lip_deriv {K : NNReal} (hw : LipschitzOnWith K w unit) :
    ∀ᵐ x : ℝ, x ∈ unit → HasDerivAt w (deriv w x) x := by
  have H : LipschitzOnWith K w (uIcc 0 1) := by rwa [uIcc_of_le zero_le_one]
  filter_upwards [H.absolutelyContinuousOnInterval.ae_differentiableAt] with x hx h
  rw [uIcc_of_le zero_le_one] at hx
  exact (hx h).hasDerivAt

lemma Pair.diff_eq (p : Pair ρ G t c u v) (d : Data ρ G M) (hc : 0 < c)
    (hx : x ∈ Icc 0 t) :
    diff u v x / c = 1 - ∫ z in x..t, scaled ρ G u v c z := by
  have hi := subint (p.left.charge_int d d.cont) hx.1 hx.2 le_rfl
  have hj := subint (p.right.charge_int d d.cont) hx.1 hx.2 le_rfl
  rw [diff, p.left.log_eq hx, p.right.log_eq hx,
    p.left.integral hx.1 hx.2 le_rfl, p.right.integral hx.1 hx.2 le_rfl]
  unfold scaled
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hi hj]
  unfold charge
  field_simp
  ring

structure Linearized (ρ G : Fn) (t : ℝ) (u : Cut) (D L : Fn) : Prop where
  cont : ContinuousOn L (Icc 0 t)
  anti : AntitoneOn L (Icc 0 t)
  terminal : L t = 1
  derivative : ∀ᵐ x : ℝ, x ∈ Ioo 0 t → HasDerivAt L (integrand ρ (deriv G) u D x) x
  primitive : ∀ x ∈ Icc 0 t, D x = ∫ z in (0:ℝ)..x, L z * u.w z

namespace Response
variable {k : ℕ → ℝ} {V : ℕ → Cut} {D : Fn}
  (h : Response ρ G M t u k V D) (d : Data ρ G M) (hρ : IsTail ρ)
  {K : NNReal} (hG : LipschitzOnWith K G unit)
include h d hρ hG

lemma log_limit (hx : x ∈ Icc 0 t) :
    Tendsto (fun n => diff u (V n) x / k n) atTop (𝓝 (adj ρ G t u D x)) := by
  have H := (tendsto_const_nhds (x := (1:ℝ))).sub
    (h.integral_limit d hρ hG (lip_deriv hG) hx.1 hx.2 le_rfl)
  unfold adj
  rw [intervalIntegral.integral_symm x t, ← sub_eq_add_neg]
  exact H.congr' (Eventually.of_forall fun n => ((h.pair n).diff_eq d (h.pos n) hx).symm)

lemma w_limit (hx : x ∈ Icc 0 t) :
    Tendsto (fun n => (u.w x - (V n).w x)/k n) atTop (𝓝 (adj ρ G t u D x * u.w x)) := by
  have H := h.log_limit d hρ hG hx
  have hv : Tendsto (fun n => log ((V n).w x)) atTop (𝓝 (log (u.w x))) := by
    have H' := (tendsto_const_nhds (x := log (u.w x))).sub (H.mul h.small)
    rw [mul_zero,sub_zero] at H'
    exact H'.congr' (Eventually.of_forall fun n => by
      dsimp [diff]
      rw [div_mul_cancel₀ _ (h.pos n).ne', sub_sub_cancel])
  have he := scaled_comp (hasDerivAt_exp _) hv H
  rw [exp_log (h.state.pos hx),mul_comm] at he
  exact he.congr' (Eventually.of_forall fun n => by
    dsimp
    rw [exp_log ((h.pair n).right.pos hx)])

lemma linearized : Linearized ρ G t u D (adj ρ G t u D) := by
  have ht := h.state.slope.time.1
  have hi : IntervalIntegrable (integrand ρ (deriv G) u D) volume 0 t :=
    dominated_int ht (h.scaled_int d d.cont) (fun n _ => h.scaled_bound d hρ hG n)
      (h.scaled_limit d (lip_deriv hG))
  constructor
  · have hc := intervalIntegral.continuousOn_primitive_interval_left (integrable_uIcc hi ht)
    rw [uIcc_of_le ht] at hc
    exact (continuousOn_const.sub hc).congr (by
      intro x _
      dsimp [adj]
      rw [intervalIntegral.integral_symm x t, sub_eq_add_neg])
  · intro x hx y hy hxy
    exact le_of_tendsto_of_tendsto (h.log_limit d hρ hG hy) (h.log_limit d hρ hG hx)
      (Eventually.of_forall fun n => div_le_div_of_nonneg_right ((h.pair n).anti d hx hy hxy)
        (h.pos n).le)
  · simp [adj]
  · filter_upwards [hi.ae_hasDerivAt_integral] with x hx hx'
    rw [uIcc_of_le ht] at hx
    exact (hx (Ioo_subset_Icc_self hx') t (right_mem_Icc.mpr ht)).const_add _
  · intro x hx
    let g (n : ℕ) (z : ℝ) := (u.w z - (V n).w z)/k n
    have H : Tendsto (fun n => ∫ z in (0:ℝ)..x, g n z) atTop
        (𝓝 (∫ z in (0:ℝ)..x, adj ρ G t u D z * u.w z)) := by
      refine uniform_limit (M := C M) hx.1
        (fun n => (subint (h.state.slope.int.sub (h.pair n).right.slope.int)
          le_rfl hx.1 hx.2).div_const _) ?_ ?_
      · intro n z hz
        have hzt : z ∈ Icc 0 t := ⟨hz.1,hz.2.trans hx.2⟩
        rw [abs_div,abs_of_pos (h.pos n),abs_of_nonneg
          (sub_nonneg.mpr ((h.pair n).le z hzt)),div_le_iff₀ (h.pos n)]
        exact ((h.pair n).slope_diff d hρ (h.upper n) hzt).trans_eq
          (by rw [C,div_eq_mul_inv,mul_comm])
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
        exact h.w_limit d hρ hG ⟨hz.1,hz.2.trans hx.2⟩
    refine tendsto_nhds_unique (h.limit x hx) (H.congr' (Eventually.of_forall fun n => ?_))
    dsimp [g,delta]
    rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
      (subint h.state.slope.int le_rfl hx.1 hx.2)
      (subint (h.pair n).right.slope.int le_rfl hx.1 hx.2),
      h.state.primitive hx,(h.pair n).right.primitive hx]
    rfl

end Response

end Sharp.Windows.Variation
