module

public import ProphetSecretary.Proofs.Fixed.DirectParameterSecant
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two elementary rate-dependent terms in fix-num.tex:418–421.
For u, integrating the curvature bound 3t² suffices on the direct range.
The mark contribution from ordinary success is concave in the rate. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.DirectCheck
open Loss Rank
namespace Parameter
open intervalIntegral

private theorem growth {l L t : ℝ} (hu : L ≤ 0.65) (ht : t ∈ unit) :
    Upper (3*t^2) (Icc l L) (fun r => exp (r*t)) := by
  let f := fun r => exp (r*t) - 3*t^2*r^2/2
  have hf (r : ℝ) : HasDerivAt f (exp (r*t)*t - 3*t^2*r) r := by
    convert ((hasDerivAt_id' r).mul_const t).exp.sub
      (((hasDerivAt_pow 2 r).const_mul (3*t^2)).div_const 2) using 1
    norm_num
    ring
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc ..) (f := f)
    (fun r _ => (hf r).continuousAt.continuousWithinAt)
    (fun r _ => (hf r).differentiableAt.differentiableWithinAt) ?_
  intro p _ q hq hpq
  rw [(hf p).deriv, (hf q).deriv]
  have hqt : q*t ≤ 0.65 :=
    (mul_le_mul_of_nonneg_right ((interior_subset hq).2.trans hu) ht.1).trans
      (mul_le_of_le_one_right (by norm_num) ht.2)
  have he : exp (q*t) ≤ 3 := (exp_le_exp.mpr hqt).trans
    ((exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 0.65)
      (by norm_num)).trans (by norm_num))
  have hi := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (p*t-q*t)) (exp_pos (q*t)).le
  rw [← exp_add, add_sub_cancel] at hi
  have hb := mul_le_mul_of_nonneg_right he
    (mul_nonneg (sub_nonneg.mpr hpq) (sq_nonneg t))
  linarith only [hb, mul_le_mul_of_nonneg_right hi ht.1]

private theorem u_integral {r a : ℝ} (hr : 0 < r) :
    (∫ t in (0:ℝ)..a, exp (r*t)) = u r a := by
  rw [integral_comp_mul_left exp hr.ne', mul_zero, integral_exp, exp_zero, smul_eq_mul, u]
  ring

theorem u_upper {l L a : ℝ} (hl : 0 < l) (hu : L ≤ 0.65) (ha : a ∈ Ioo (0:ℝ) 1) :
    Upper 1 (Icc l L) (fun r => u r a) := by
  refine (upper_iff (convex_Icc ..)).mpr ?_
  intro p hp q hq hpq α β hα hβ he
  let E := α*β*(q-p)^2/2
  have hE : 0 ≤ E := by unfold E; positivity
  have hc (r : ℝ) : IntervalIntegrable (fun t => exp (r*t)) volume 0 a :=
    (show Continuous (fun t => exp (r*t)) by fun_prop).intervalIntegrable _ _
  have hw : α*p+β*q ∈ Icc l L := (convex_Icc l L) hp hq hα hβ he
  have hh : (∫ t in (0:ℝ)..a, α*exp (p*t) + β*exp (q*t) - exp ((α*p+β*q)*t)) ≤
      ∫ t in (0:ℝ)..a, 3*t^2*E := by
    apply integral_mono_on ha.1.le
      ((((hc p).const_mul α).add ((hc q).const_mul β)).sub (hc _))
      ((show Continuous (fun t : ℝ => 3*t^2*E) by fun_prop).intervalIntegrable _ _)
    intro t ht
    exact (upper_iff (convex_Icc ..)).mp (growth hu ⟨ht.1,ht.2.trans ha.2.le⟩)
      p hp q hq hpq α β hα hβ he
  rw [intervalIntegral.integral_sub (((hc p).const_mul α).add ((hc q).const_mul β)) (hc _),
    integral_add ((hc p).const_mul α) ((hc q).const_mul β),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    u_integral (hl.trans_le hp.1), u_integral (hl.trans_le hq.1), u_integral (hl.trans_le hw.1),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_pow] at hh
  norm_num at hh
  change _ ≤ 1*E
  linarith only [hh, mul_le_mul_of_nonneg_right (show a^3 ≤ 1 from pow_le_one₀ ha.1.le ha.2.le) hE]

theorem success_upper {l L z x : ℝ} (hl : 0 < l) (_hu : L ≤ 0.65)
    (hz : z ∈ unit) (hx : x ∈ unit) (D : ℝ) :
    Upper 0 (Icc l L) (fun r => cplus * success (r*z) * x - D) ∧
    (∀ p ∈ Icc l L, ∀ q ∈ Icc l L, p ≤ q →
      (cplus * success (q*z) * x - D) - (cplus * success (p*z) * x - D) ≤ cplus*(q-p)) := by
  have hc : 0 ≤ cplus := by norm_num [cplus]
  constructor
  · refine (upper_iff (convex_Icc ..)).mpr ?_
    intro p _ q _ _ α β hα hβ he
    have hh := convexOn_exp.2 (mem_univ (-(p*z))) (mem_univ (-(q*z))) hα hβ he
    simp only [smul_eq_mul] at hh
    rw [show α * -(p*z) + β * -(q*z) = -((α*p+β*q)*z) by ring] at hh
    unfold success
    linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg hc hx.1),
      congrArg (· * (cplus*x-D)) he]
  intro p hp q _ hpq
  have hi := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (p*z-q*z)) (exp_pos (-(p*z))).le
  rw [← exp_add, show -(p*z)+(p*z-q*z) = -(q*z) by ring] at hi
  have he := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (hl.le.trans hp.1) hz.1))
  have hs : success (q*z) - success (p*z) ≤ q-p := by
    have hb := mul_le_of_le_one_left (mul_nonneg (sub_nonneg.mpr hpq) hz.1) he
    unfold success
    linarith only [hi,hb,mul_le_of_le_one_right (sub_nonneg.mpr hpq) hz.2]
  have hw := (mul_le_mul_of_nonneg_right hs hx.1).trans
    (mul_le_of_le_one_right (sub_nonneg.mpr hpq) hx.2)
  linarith only [mul_le_mul_of_nonneg_left hw hc]

end Parameter
end Sharp.Fixed.DirectCheck
