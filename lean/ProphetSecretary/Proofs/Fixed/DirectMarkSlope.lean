module

public import ProphetSecretary.Proofs.Fixed.DirectCheckCurve
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology
namespace Sharp.Fixed.DirectCheck.Mark
open Loss
variable {l a x y z s m : ℝ} {f w : Fn}


/-! The inverse slope estimates in fix-num.tex 359–368.
Both slopes can be rounded down while retaining the sum of inverse
slopes at most seven. We use 1/4 for U' and 1/3 for v'. -/

private theorem initial (hx : x ∈ unit) :
    x^2/2 - x^3/3 ≤ 1 - (1+x)*exp (-x) := by
  let g := fun t => 1 - (1+t)*exp (-t) - (t^2/2 - t^3/3)
  have hc : Continuous g := by unfold g; fun_prop
  have hd (t) : HasDerivAt g (t * (exp (-t) - (-t+1))) t := by
    refine (((((hasDerivAt_id' t).const_add 1).fun_mul
      (hasDerivAt_id' t).neg.exp).const_sub 1).fun_sub
      (((hasDerivAt_pow 2 t).div_const 2).fun_sub
      ((hasDerivAt_pow 3 t).div_const 3))).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    hc.continuousOn (fun t _ => (hd t).hasDerivWithinAt) (fun t ht =>
      mul_nonneg (interior_subset ht).1 (sub_nonneg.mpr (add_one_le_exp _)))
  have he := hm (left_mem_Icc.mpr zero_le_one) hx hx.1
  simpa [g,sub_nonneg] using he

private theorem extra (hx : x ∈ unit) :
    1 ≤ (1+x+x^2)*exp (-x) := by
  let g := fun t => (1+t+t^2)*exp (-t)
  have hc : Continuous g := by unfold g; fun_prop
  have hd (t) : HasDerivAt g (t * (1-t) * exp (-t)) t := by
    refine ((((hasDerivAt_id' t).const_add 1).fun_add (hasDerivAt_pow 2 t)).fun_mul
      (hasDerivAt_id' t).neg.exp).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    hc.continuousOn (fun t _ => (hd t).hasDerivWithinAt) (fun t ht =>
      mul_nonneg (mul_nonneg (interior_subset ht).1 (sub_nonneg.mpr (interior_subset ht).2))
        (exp_pos _).le)
  simpa [g] using hm (left_mem_Icc.mpr zero_le_one) hx hx.1

theorem pending (hl : 0 < l) (hu : l ≤ 0.7) (ha : 0 < a) (hs : s ∈ Ioo (0:ℝ) 1) :
    1/4 ≤ Linear.slope l a s := by
  let t := pos (s-a)
  have ht : t ∈ Icc 0 s := ⟨le_max_right _ _,max_le (sub_le_self _ ha.le) hs.1.le⟩
  have hv : pos ((affine l a).v s) = I l t := by
    rcases le_total s a with he|he
    · rw [pos,max_eq_right ((Linear.v_sign hl).mpr he)]
      simp [t,pos,max_eq_right (sub_nonpos.mpr he),I]
    have hn : 0 ≤ (affine l a).v s := div_nonneg
      (sub_nonneg.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hl.le) (sub_nonneg.mpr he)))) hl.le
    rw [pos,max_eq_left hn]
    simp [affine,t,pos,max_eq_left (sub_nonneg.mpr he)]
  have hid : (l*s)^2 * Linear.slope l a s =
      (1-(1+l*s)*exp (-(l*s))) + ((1+l*t+(l*t)*(l*s))*exp (-(l*t))-1) := by
    rw [Linear.slope,gap,hv]
    change (l*s)^2*(1-l*((s-I l s + I l t - t*exp (-l*t))/(s*l)) -
      (((s-I l s + I l t - t*exp (-l*t))/(s*l))-I l t)/s) = _
    have := hs.1
    unfold I
    simp only [neg_mul]
    field_simp
    ring
  have hs₀ := mul_pos hl hs.1
  have hs₁ := (mul_le_of_le_one_right hl.le hs.2.le).trans hu
  have ht₀ := mul_nonneg hl.le ht.1
  have ht₁ := mul_le_mul_of_nonneg_left ht.2 hl.le
  have hb : l*s ≤ 1 := hs₁.trans (by norm_num)
  have he : 1 ≤ (1+l*t+(l*t)*(l*s))*exp (-(l*t)) := by
    refine (extra ⟨ht₀,ht₁.trans hb⟩).trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl ?_) (exp_pos _).le)
    rw [sq]
    exact mul_le_mul_of_nonneg_left ht₁ ht₀
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs₀)
  rw [hid]
  linarith only [he,initial ⟨hs₀.le,hb⟩,
    mul_le_mul_of_nonneg_left (show l*s ≤ 3/4 by linarith) (sq_nonneg (l*s))]

theorem spent (hl : 0 < l) (hu : l ≤ 0.7) (ha : 0 < a) (hs : s ∈ Ioo (0:ℝ) 1) :
    1/3 ≤ 1-l*(affine l a).v s := by
  change _ ≤ 1-l*((1-exp (-l*(s-a)))/l)
  rw [mul_div_cancel₀ _ hl.ne',sub_sub_cancel]
  have hh' := mul_le_of_le_one_right hl.le ((sub_le_self s ha.le).trans hs.2.le)
  have hw : (0.65:ℝ) ≤ exp (-l*(s-a)/2) := by
    refine le_trans ?_ (add_one_le_exp _)
    linarith only [hu,hh']
  have hh := pow_le_pow_left₀ (by norm_num) hw 2
  rw [sq (exp _),← exp_add,add_halves] at hh
  linarith only [hh]

end Sharp.Fixed.DirectCheck.Mark
