module

public import ProphetSecretary.Proofs.FO.SharpnessLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.FO.Extreme
open Quad IID.Finite
variable {g u v : ℝ} {n : ℕ}

/- free-order.tex:1835–1858. Integrate the difference between the
limiting and finite tails before multiplying by the bounded density
squared. This gives an explicit uniform estimate. -/

def gap (n : ℕ) (s : ℝ) := -log s - n*(1-s^((n:ℝ)⁻¹))

lemma gap_nonneg (hn : 0 < n) (hu : 0 < u) : 0 ≤ gap n u := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := log_le_sub_one_of_pos (rpow_pos_of_pos hu ((n:ℝ)⁻¹))
  rw [log_rpow hu,inv_mul_le_iff₀ hn'] at h
  unfold gap
  linarith

lemma root_cont (n : ℕ) : Continuous (fun s : ℝ => s^((n:ℝ)⁻¹)) :=
  continuous_id.rpow_const (fun _ => Or.inr (by positivity))

lemma gap_int (n : ℕ) (a b : ℝ) : IntervalIntegrable (gap n) volume a b :=
  intervalIntegral.intervalIntegrable_log'.neg.sub
    ((continuous_const.mul (continuous_const.sub (root_cont n))).intervalIntegrable _ _)

lemma gap_integral (hn : 0 < n) : (∫ s in (0:ℝ)..1, gap n s) = 1/((n:ℝ)+1) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold gap
  have hl : IntervalIntegrable (fun s => -log s) volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'.neg
  have hr : Continuous (fun s : ℝ => n*(1-s^((n:ℝ)⁻¹))) :=
    continuous_const.mul (continuous_const.sub (root_cont n))
  rw [intervalIntegral.integral_sub hl (hr.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      intervalIntegrable_const ((root_cont n).intervalIntegrable _ _), intervalIntegral.integral_neg,
    integral_log_from_zero, integral_rpow (Or.inl (by linarith [(inv_pos.mpr hn')])),
    Real.zero_rpow (by positivity), Real.one_rpow, intervalIntegral.integral_const]
  simp
  field_simp
  ring

lemma gap_weighted (hg : g ∈ Ioo (0:ℝ) 1) (hn : 0 < n) (hu : u ∈ Icc (0:ℝ) 1) :
    (∫ s in u..1, gap n s * (density g s)^2) ∈ Icc 0 ((density g 0)^2/((n:ℝ)+1)) := by
  have hq : Continuous (fun s => (density g s)^2) := (density_cont hg).pow 2
  have hi := (gap_int n u 1).mul_continuousOn hq.continuousOn
  have h0 {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : 0 ≤ ∫ s in a..b, gap n s := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_nonneg measurableSet_Ioc fun s hs => gap_nonneg hn (ha.trans_lt hs.1)
  constructor
  · rw [intervalIntegral.integral_of_le hu.2]
    exact setIntegral_nonneg measurableSet_Ioc fun s hs =>
      mul_nonneg (gap_nonneg hn (hu.1.trans_lt hs.1)) (sq_nonneg _)
  · have hh := intervalIntegral.integral_mono_on_of_le_Ioo hu.2 hi
      ((gap_int n u 1).mul_const ((density g 0)^2)) fun s hs =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (density_pos hg s).le
          (density_anti hg (by simp) ⟨hu.1.trans hs.1.le,hs.2.le⟩ (hu.1.trans hs.1.le)) 2)
          (gap_nonneg hn (hu.1.trans_lt hs.1))
    rw [intervalIntegral.integral_mul_const] at hh
    refine hh.trans ?_
    have h := intervalIntegral.integral_add_adjacent_intervals (gap_int n 0 u) (gap_int n u 1)
    rw [gap_integral hn] at h
    rw [one_div] at h
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [h0 (le_refl 0) hu.1]) (sq_nonneg _)

lemma bounded_gain (hg : g ∈ Ioo (0:ℝ) 1) (hn : 0 < n) (hu : u ∈ Icc (0:ℝ) 1) :
    density g u - g - n*(step (bounded g n) (B g u) - B g u) ∈
      Icc 0 ((density g 0)^2/((n:ℝ)+1)) := by
  have hq : Continuous (fun s => (density g s)^2) := (density_cont hg).pow 2
  have hi := intervalIntegral.intervalIntegrable_log'.mul_continuousOn
    (hq.continuousOn (s:=uIcc u 1))
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.2
    (density_cont hg).continuousOn
    (fun s hs => density_deriv hg ⟨hu.1.trans_lt hs.1,hs.2⟩) hi
  rw [density_end] at hd
  rw [← P_one _ (bounded_offer hg n), bounded_P hg hu hn, add_sub_cancel_left]
  simp only [pow_one]
  have h := gap_weighted hg hn hu
  simp only [gap,sub_mul (-log _) _ _,neg_mul,mul_assoc] at h
  have hf : Continuous (fun s : ℝ => (1-s^((n:ℝ)⁻¹)) * (density g s)^2) :=
    (continuous_const.sub (root_cont n)).mul hq
  have hi' : IntervalIntegrable (fun s => -(log s*(density g s)^2)) volume u 1 := hi.neg
  rw [intervalIntegral.integral_sub hi' ((hf.intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, hd,neg_sub] at h
  exact h

end Sharp.FO.Extreme
