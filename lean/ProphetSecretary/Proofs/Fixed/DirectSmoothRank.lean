module

public import ProphetSecretary.Proofs.Fixed.DirectCheckCurve
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The rank curvature estimate for the weighted price correction. -/

@[expose] public section
noncomputable section
namespace Sharp.Fixed.DirectCheck
open Set MeasureTheory Real Loss Rank

variable {l a x s : ℝ}

theorem price_le_time (hl : l ∈ Ioc (0:ℝ) 0.65) (ha : a ∈ Ioo (0:ℝ) 1) (hs : s ∈ unit) :
    (affine l a).U s ≤ s := by
  have b := Linear.bellman hl.1 (by linarith [hl.2]) ha
  have hm : MonotoneOn (fun s => s-(affine l a).U s) unit := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (continuousOn_id.sub b.cont)
      (fun s hs => ?_) (fun s hs => ?_)
    · rw [interior_Icc] at hs
      exact ((hasDerivAt_id' s).sub (b.pending s hs)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      exact ((hasDerivAt_id' s).sub (b.pending s hs)).deriv.ge.trans'
        (sub_nonneg.mpr (b.upper_slope hs))
  have he := hm ⟨le_rfl,zero_le_one⟩ hs hs.1
  dsimp only at he
  rwa [b.zero,sub_self,sub_nonneg] at he

private def psi (l a x s : ℝ) :=
  s * pos ((affine l a).U s - x) + (1-s) * pos ((affine l a).v s - x)

private theorem psi_mem (hl : l ∈ Ioc (0:ℝ) 0.65) (ha : a ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ unit) (hs : s ∈ unit) : psi l a x s ∈ Icc 0 s := by
  have hu := price_le_time hl ha hs
  have hv := ((Linear.bellman hl.1 (by linarith [hl.2]) ha).order s hs).trans hu
  have h₁ := sub_nonneg.mpr hs.2
  have hp (v : ℝ) (hv : v ≤ s) : pos (v-x) ≤ s :=
    max_le ((sub_le_self _ hx.1).trans hv) hs.1
  exact ⟨add_nonneg (mul_nonneg hs.1 (le_max_right _ _)) (mul_nonneg h₁ (le_max_right _ _)),
    (add_le_add (mul_le_mul_of_nonneg_left (hp _ hu) hs.1)
      (mul_le_mul_of_nonneg_left (hp _ hv) h₁)).trans_eq (by ring)⟩

private def coeff (s : ℝ) := (1-s)^2*s

private theorem rank_point (l : ℝ) {v : ℝ} (hs : s ∈ unit) (hv : v ∈ Icc 0 s) :
    ConcaveOn ℝ (Icc 0 l) (fun ρ => exp (-ρ*(1-s))*v - coeff s*ρ^2/2) := by
  let f := fun ρ => exp (-ρ*(1-s))*v - coeff s*ρ^2/2
  have hd (ρ : ℝ) : HasDerivAt f (-(1-s)*exp (-ρ*(1-s))*v - coeff s*ρ) ρ := by
    convert ((((hasDerivAt_id' ρ).neg.mul_const (1-s)).exp).mul_const v).sub
      (((hasDerivAt_pow 2 ρ).const_mul (coeff s)).div_const 2) using 1
    norm_num
    ring
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) (f:=f)
    (fun ρ _ => (hd ρ).continuousAt.continuousWithinAt)
    (fun ρ _ => (hd ρ).differentiableAt.differentiableWithinAt) ?_
  intro r hr t ht hrt
  rw [interior_Icc] at hr
  rw [(hd r).deriv,(hd t).deriv]
  have hc := sub_nonneg.mpr hs.2
  have hu := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.1.le) hc)
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((r-t)*(1-s)))
    (exp_pos (-r*(1-s))).le
  rw [← exp_add,show -r*(1-s)+(r-t)*(1-s) = -t*(1-s) by ring] at he
  have he' : exp (-r*(1-s)) - exp (-t*(1-s)) ≤ (t-r)*(1-s) := by
    linarith only [he,mul_le_of_le_one_left (mul_nonneg (sub_nonneg.mpr hrt) hc) hu]
  have hm := mul_le_mul he' hv.2 hv.1 (mul_nonneg (sub_nonneg.mpr hrt) hc)
  unfold coeff
  linarith only [mul_le_mul_of_nonneg_left hm hc]

private theorem coeff_int : (∫ s in (0:ℝ)..1, coeff s) = 1/12 := by
  have he : coeff = fun s => s - 2*s^2 + s^3 := by funext s; unfold coeff; ring
  rw [he,intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),intervalIntegral.integral_const_mul,
    integral_id,integral_pow,integral_pow]
  norm_num

theorem curve_rank (hl : l ∈ Ioc (0:ℝ) 0.65) (ha : a ∈ Ioo (0:ℝ) 1) :
    ∀ x ∈ unit, Upper (1/12) (Icc 0 l) (fun ρ => value l a ρ x) := by
  intro x hx
  let F (ρ s : ℝ) := integrand l a ρ x s - coeff s*ρ^2/2
  have hi (ρ : ℝ) : IntervalIntegrable (integrand l a ρ x) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    have hu := Linear.U_cont hl.1 ha.1
    have hv : ContinuousOn (affine l a).v unit :=
      fun s _ => (Linear.v_deriv hl.1 a s).continuousAt.continuousWithinAt
    have hw : ContinuousOn (fun s => exp (-ρ*(1-s))) unit := by fun_prop
    exact hw.mul
      ((continuousOn_id.mul ((hu.sub continuousOn_const).sup continuousOn_const)).add
        ((continuousOn_const.sub continuousOn_id).mul ((hv.sub continuousOn_const).sup
          continuousOn_const)))
  have hj (ρ : ℝ) : IntervalIntegrable (fun s => coeff s*ρ^2/2) volume 0 1 :=
    Continuous.intervalIntegrable (by unfold coeff; fun_prop) _ _
  have hk (ρ : ℝ) : IntervalIntegrable (F ρ) volume 0 1 := (hi ρ).sub (hj ρ)
  have he (ρ : ℝ) : (∫ s in (0:ℝ)..1, F ρ s) = correction l a ρ x - 1/12*ρ^2/2 := by
    unfold F
    rw [intervalIntegral.integral_sub (hi ρ) (hj ρ),intervalIntegral.integral_div,
      intervalIntegral.integral_mul_const,coeff_int]
    rfl
  refine ⟨convex_Icc _ _,?_⟩
  intro r hr t ht α β hα hβ hab
  have hm := intervalIntegral.integral_mono_on zero_le_one
    (((hk r).const_mul α).add ((hk t).const_mul β)) (hk (α*r+β*t))
    (fun s hs => (rank_point l hs (psi_mem hl ha hx hs)).2 hr ht hα hβ hab)
  rw [intervalIntegral.integral_add ((hk r).const_mul α) ((hk t).const_mul β),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,he,he,he] at hm
  have hs := convexOn_exp.2 (mem_univ (-r)) (mem_univ (-t)) hα hβ hab
  simp only [smul_eq_mul] at hs ⊢
  rw [show α*(-r)+β*(-t) = -(α*r+β*t) by ring] at hs
  have hh : α*success r + β*success t ≤ success (α*r+β*t) := by
    unfold success
    linarith only [hab,hs]
  unfold value
  linarith only [hm,mul_le_mul_of_nonneg_right hh
    (mul_nonneg (show 0 ≤ cplus by unfold cplus; norm_num) hx.1)]

end Sharp.Fixed.DirectCheck
