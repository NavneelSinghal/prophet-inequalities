module

public import ProphetSecretary.Proofs.Fixed.DirectSmoothPending
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Convexity of the spent-price term after adding the quadratic.
Before the price turns positive, its derivative is bounded by two.
This allows us to take a maximum of two convex functions on the full
time interval. -/

@[expose] public section
noncomputable section
namespace Sharp.Fixed.DirectCheck
open Set MeasureTheory Real Loss Rank

variable {l a x s ρ : ℝ}

private theorem spent_sec {v : ℝ} (hl : l ∈ Ioc (0:ℝ) 0.65) (hr : ρ ∈ Icc 0 l)
    (hx : 0 ≤ x) (hs : s ∈ unit) (hv : v ≤ 1) (hw : 1-l*v ∈ Icc (0:ℝ) 2) :
    -6 ≤ (2*ρ*(1-s)-l*(1-s)-2)*(1-l*v) - ρ*(2-ρ*(1-s))*(v-x) := by
  have hd : 1-s ∈ unit := ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
  have he := mul_nonneg hr.1 hd.1
  have he' := (mul_le_of_le_one_right hr.1 hd.2).trans (hr.2.trans hl.2)
  have hc : ρ*(2-ρ*(1-s)) ∈ Icc (0:ℝ) 2 :=
    ⟨mul_nonneg hr.1 (by linarith only [he']),
      (mul_le_mul_of_nonneg_left (sub_le_self _ he) hr.1).trans (by linarith only [hr.2,hl.2])⟩
  have hk : -3 ≤ 2*ρ*(1-s)-l*(1-s)-2 := by
    linarith only [he,mul_le_of_le_one_right hl.1.le hd.2,hl.2]
  have hw' := mul_le_mul_of_nonneg_right hk hw.1
  rcases le_total v 0 with hn|hn
  · linarith only [hw',hw.2,mul_nonpos_of_nonneg_of_nonpos hc.1 (sub_nonpos.mpr (hn.trans hx))]
  · have hh := mul_le_mul_of_nonneg_left ((sub_le_self v hx).trans hv) hc.1
    linarith only [hw',mul_nonneg hl.1.le hn,hh,hc.2]

private theorem raw_convex (hl : l ∈ Ioc (0:ℝ) 0.65) (ha : a ∈ Ioo (0:ℝ) 1)
    (hr : ρ ∈ Icc 0 l) (hx : x ∈ unit) :
    ConvexOn ℝ unit (fun s => exp (-ρ*(1-s))*(1-s)*((affine l a).v s-x) + 6*s^2/2) := by
  let v := (affine l a).v
  let E := fun s : ℝ => exp (-ρ*(1-s))
  let F := fun s : ℝ => E s*(1-s)*(v s-x) + 6*s^2/2
  let G := fun s : ℝ =>
    E s * ((ρ*(1-s)-1)*(v s-x) + (1-s)*(1-l*v s)) + 6*s
  let H := fun s : ℝ =>
    E s * ((2*ρ*(1-s)-l*(1-s)-2)*(1-l*v s) - ρ*(2-ρ*(1-s))*(v s-x)) + 6
  have hE (s : ℝ) : HasDerivAt E (ρ*E s) s := by
    convert (((hasDerivAt_id' s).const_sub 1).const_mul (-ρ)).exp using 1
    unfold E
    ring
  have hv (s : ℝ) : HasDerivAt v (1-l*v s) s := Linear.v_deriv hl.1 a s
  have hF (s : ℝ) : HasDerivAt F (G s) s := by
    convert (((hE s).fun_mul ((hasDerivAt_id' s).const_sub 1)).fun_mul
      ((hv s).sub_const x)).add (((hasDerivAt_pow 2 s).const_mul 6).div_const 2) using 1
    unfold G
    norm_num
    ring
  have hG (s : ℝ) : HasDerivAt G (H s) s := by
    have h := (hasDerivAt_id' s).const_sub 1
    convert ((hE s).fun_mul (((((h.const_mul ρ).sub_const 1).fun_mul ((hv s).sub_const x))).add
      (h.fun_mul (((hv s).const_mul l).const_sub 1)))).add
        ((hasDerivAt_id' s).const_mul 6) using 1
    unfold H
    simp only [Pi.add_apply]
    ring
  have hh (s : ℝ) (hs : s ∈ unit) : 0 ≤ H s := by
    have he : 1-l*v s = exp (-l*(s-a)) := by
      change 1-l*((1-exp (-l*(s-a)))/l) = _
      rw [mul_div_cancel₀ _ hl.1.ne',sub_sub_cancel]
    have hw : 1-l*v s ∈ Icc (0:ℝ) 2 := by
      rw [he]
      have he' : exp 0.65 ≤ 2 := by
        apply (Real.exp_bound' (by norm_num) (by norm_num) (n:=3) (by decide)).trans
        norm_num [Finset.sum_range_succ,Nat.factorial]
      refine ⟨(exp_pos _).le,(exp_le_exp.mpr ?_).trans he'⟩
      linarith only [hl.2,mul_nonneg hl.1.le hs.1,
        mul_le_of_le_one_right hl.1.le ha.2.le]
    have hub := ((Linear.bellman hl.1 (by linarith [hl.2]) ha).order s hs).trans
      ((price_le_time hl ha hs).trans hs.2)
    have hE' : E s ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.1) (sub_nonneg.mpr hs.2))
    have hc := mul_le_mul_of_nonneg_left (spent_sec hl hr hx.1 hs hub hw)
      (show 0 ≤ E s from (exp_pos _).le)
    unfold H
    -- The exponential factor is at most one.
    linarith only [hE',hc]
  have hm : MonotoneOn G unit := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s _ => (hG s).continuousAt.continuousWithinAt)
      (fun s _ => (hG s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [(hG s).deriv]
    exact hh s (interior_subset hs)
  refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 1) (f:=F)
    (fun s _ => (hF s).continuousAt.continuousWithinAt)
    (fun s _ => (hF s).differentiableAt.differentiableWithinAt) ?_
  intro s hs t ht hst
  rw [(hF s).deriv,(hF t).deriv]
  exact hm (interior_subset hs) (interior_subset ht) hst

theorem curve_time (hl : l ∈ Ioc (0:ℝ) 0.65) (ha : a ∈ Ioo (0:ℝ) 1) :
    ∀ ρ ∈ Icc 0 l, ∀ x ∈ unit,
      ConvexOn ℝ unit (fun s => integrand l a ρ x s + 6*s^2/2) := by
  intro ρ hr x hx
  have hq : ConvexOn ℝ unit (fun s => 6*s^2/2) := by
    refine ⟨convex_Icc _ _,?_⟩
    intro u _ v _ α β hα hβ he
    simp only [smul_eq_mul]
    linarith only [mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (u-v)),
      congrArg (· * (α*u^2+β*v^2)) he]
  have hg := (raw_convex hl ha hr hx).sup hq
  refine ((weighted_pending hl ha hr.1 x).add hg).congr ?_
  intro s hs
  change exp (-ρ*(1-s)) * (s * pos ((affine l a).U s - x)) +
    max (exp (-ρ*(1-s))*(1-s)*((affine l a).v s-x)+6*s^2/2) (6*s^2/2) =
    integrand l a ρ x s + 6*s^2/2
  rw [integrand,mul_add,← mul_assoc _ (1-s),pos,pos,
    mul_max_of_nonneg _ _ (mul_nonneg (exp_pos _).le (sub_nonneg.mpr hs.2)),mul_zero,add_assoc,
    ← max_add_add_right]
  simp

end Sharp.Fixed.DirectCheck
