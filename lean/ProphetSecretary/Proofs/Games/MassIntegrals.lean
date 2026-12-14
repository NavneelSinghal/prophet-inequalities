module

public import ProphetSecretary.Proofs.Games.MassReduction
public import ProphetSecretary.Proofs.Prices.Rounding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Lower bounds for the two mass integrals. In the gain integral we can
stop at any point in [0,1] and replace the positive part by its argument.
This also covers a rounded slope of zero. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Set
namespace Sharp.PS.Mass
open Sharp.Prices.Cert

def lowerB (v : ℕ) := v - ce (m2 v) 2

def lowerI (u C : ℕ) :=
  let t := min S (lo u C)
  dn u (lowerB t) - up (up C (m2 t)) (S/2 - t/3)

private theorem lowerB_val {v : ℕ} (h : val v ≤ 1) :
    val (lowerB v) ≤ val v - (val v)^2/2 := by
  refine sub_dn le_rfl (ce2 (le_m2 v)) ?_
  linarith only [nn v, mul_le_mul_of_nonneg_left h (nn v)]

theorem lowerB_le {a V r : ℝ} {v : ℕ} (h : val v ≤ cutoff a V r) :
    val (lowerB v) ≤ B a V r := by
  have hh : cutoff a V r ≤ 1 := min_le_left _ _
  have hx := h.trans hh
  refine (lowerB_val hx).trans ?_
  unfold B
  linarith only [mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ 2 - cutoff a V r - val v by linarith only [hh,hx])]

private theorem partial_integral (x y t : ℝ) :
    x*(t-t^2/2) - y*t^2*(1/2-t/3) = ∫ s in (0:ℝ)..t, (1-s) * (x-y*s) := by
  have he (s : ℝ) : (1-s)*(x-y*s) = x-(x+y)*s+y*s^2 := by ring
  simp_rw [he]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_id,integral_pow]
  norm_num
  ring

theorem lowerI_le {a V r : ℝ} {u C : ℕ} (ha : val u ≤ a) (hc : Γ V r ≤ val C) :
    val (lowerI u C) ≤ I a V r := by
  let t := min S (lo u C)
  have ht : val t ≤ 1 := (val_le.mpr (min_le_left S (lo u C))).trans_eq val_one
  have hp : val C * (val t)^2 * (1/2 - val t/3) ≤ val (up (up C (m2 t)) (S/2-t/3)) :=
    up_of (up_of le_rfl (le_m2 t) (sq_nonneg _))
      (sub_up val_half.ge (fl3 le_rfl)) (by linarith only [ht])
  have hi (d : ℝ) : IntervalIntegrable (fun s => (1-s)*pos (a-Γ V r*s)) volume 0 d :=
    Continuous.intervalIntegrable (by unfold pos; fun_prop) _ _
  rw [lowerI,val_sub_pos,I]
  refine max_le ?_ (intervalIntegral.integral_nonneg zero_le_one fun _ hs =>
    mul_nonneg (sub_nonneg.mpr hs.2) (le_max_right _ _))
  refine (sub_le_sub (dn_of (le_refl (val u)) (lowerB_val ht)) hp).trans ?_
  rw [partial_integral]
  refine (intervalIntegral.integral_mono_on (nn t)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (hi (val t)) ?_).trans ?_
  · intro s hs
    exact mul_le_mul_of_nonneg_left
      ((sub_le_sub ha (mul_le_mul_of_nonneg_right hc hs.1)).trans (le_max_left _ _))
      (sub_nonneg.mpr (hs.2.trans ht))
  · refine intervalIntegral.integral_mono_interval le_rfl (nn t) ht ?_ (hi 1)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact mul_nonneg (sub_nonneg.mpr hs.2) (le_max_right _ _)

end Sharp.PS.Mass
