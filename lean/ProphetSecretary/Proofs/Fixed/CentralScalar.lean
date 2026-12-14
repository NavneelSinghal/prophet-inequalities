module

public import ProphetSecretary.Proofs.Fixed.CentralMoments
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.Central
open Loss
variable {F : Reduction} {ν : Law} {z : ℝ} {i : ℕ}
open Loss
variable {x y : ℝ}

theorem C₁_eq (l a x : ℝ) :
    C₁ l a x = 0.72 * exp (-l) - meanLength l a x + success l * second l a x := by
  unfold C₁ meanLength second
  ring

private theorem as_integral (l a x : ℝ) :
    C₁ l a x = 0.72 * exp (-l) - ∫ u in (0:ℝ)..1,
      (affine l a).totalLength x u - (success l / 2) * ((affine l a).totalLength x u)^2 := by
  rw [intervalIntegral.integral_sub (length_int _ _) ((square_int _ _).const_mul _),
    intervalIntegral.integral_const_mul]
  unfold C₁
  ring

theorem C₁_anti (h : F.base) : Antitone (C₁ F.l F.a) := by
  intro x y he
  rw [as_integral,as_integral]
  refine sub_le_sub_left (intervalIntegral.integral_mono_on zero_le_one
    ((length_int _ _).sub ((square_int _ _).const_mul _))
    ((length_int _ _).sub ((square_int _ _).const_mul _)) ?_) _
  intro u hu
  let L := fun t => (affine F.l F.a).totalLength t u
  have hx : L x ∈ unit := length_mem _ _ hu
  have hy : L y ∈ unit := length_mem _ _ hu
  have hl : success F.l ≤ 1 := sub_le_self _ (exp_pos _).le
  have hh : 0 ≤ 2 - success F.l * (L x + L y) := by
    linarith only [hx.2,hy.2,mul_le_of_le_one_left (add_nonneg hx.1 hy.1) hl]
  change L x - success F.l / 2 * (L x)^2 ≤ L y - success F.l / 2 * (L y)^2
  have hxy : L x ≤ L y := length_mono h he u
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) hh]

theorem second_bounds (l a x : ℝ) : 0 ≤ second l a x ∧ 2 * second l a x ≤ meanLength l a x := by
  unfold second meanLength
  constructor
  · exact div_nonneg (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _) (by norm_num)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine intervalIntegral.integral_mono_on zero_le_one (square_int _ _) (length_int _ _)
    (fun u hu => ?_)
  rw [sq]
  exact mul_le_of_le_one_right (length_mem _ _ hu).1 (length_mem _ _ hu).2

private theorem from_deriv {f g : Fn} (hd : ∀ t, HasDerivAt f (g t) t)
    (h₀ : f 0 = 0) (hg : ∀ t ≥ 0, 0 ≤ g t) (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (f := f) (f' := g)
    (convex_Ici (0:ℝ)) (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt) (fun t ht => hg t (interior_subset ht))
  exact h₀.ge.trans (hm (show (0:ℝ) ∈ Ici 0 from le_rfl) hx hx)

private theorem exp_quadratic (hx : 0 ≤ x) : x + x^2/2 ≤ exp x - 1 := by
  apply sub_nonneg.mp
  apply from_deriv (f := fun t => exp t - 1 - (t + t^2/2))
    (g := fun t => exp t - (1+t)) _ (by simp) _ hx
  · intro t
    have ht := hasDerivAt_id' t
    apply (((Real.hasDerivAt_exp t).sub_const 1).fun_sub
      (ht.fun_add ((ht.pow 2).div_const 2))).congr_deriv
    ring
  · intro t _
    linarith only [add_one_le_exp t]

private theorem ratio (hx : 0 ≤ x) : 2*(1-exp (-x)) ≤ x*(1+exp (-x)) := by
  have he : 0 ≤ x + 2 - (2-x)*exp x := by
    refine from_deriv (f := fun t => t + 2 - (2-t)*exp t)
      (g := fun t => 1-(1-t)*exp t) ?_ (by norm_num) ?_ hx
    · intro t
      have ht := hasDerivAt_id' t
      apply ((ht.add_const 2).fun_sub
        ((ht.const_sub 2).fun_mul (Real.hasDerivAt_exp t))).congr_deriv
      ring
    · intro t _
      have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (-t)) (exp_pos t).le
      rw [← exp_add,neg_add_cancel,exp_zero] at hh
      linarith
  have hh := mul_nonneg he (exp_pos (-x)).le
  rw [sub_mul,mul_assoc (2-x),← exp_add,add_neg_cancel,exp_zero] at hh
  linarith

theorem quadratic_nonneg (h : F.base) (hz : reference F.l F.a z) (hx : x ≤ z) :
    success F.l * second F.l F.a x ≤ F.l * (0.72*exp (-F.l)/2) := by
  have hc : 0 ≤ C₁ F.l F.a x := hz.2.1.ge.trans (C₁_anti h hx)
  rw [C₁_eq,success] at hc
  obtain ⟨hl,hu⟩ := second_bounds F.l F.a x
  have hh : (1+exp (-F.l)) * second F.l F.a x ≤ 0.72 * exp (-F.l) := by
    linarith only [hc,hu]
  have hp := (Gain.l_pos h).le
  unfold success
  linarith only [mul_le_mul_of_nonneg_right (ratio hp) hl, mul_le_mul_of_nonneg_left hh hp]

private theorem chord (hx : 0 ≤ x) (hy : x ≤ y) (hy' : 0 < y) :
    y * (exp (-y)*(exp x-1)) ≤ x * success y := by
  rcases hx.eq_or_lt with rfl|hx
  · simp
  have hh := convexOn_exp.secant_mono (a:=0) (x:=x) (y:=y) (mem_univ _) (mem_univ _)
    (mem_univ _) hx.ne' hy'.ne' hy
  rw [exp_zero,sub_zero,sub_zero,div_le_div_iff₀ hx hy'] at hh
  have hm := mul_le_mul_of_nonneg_left hh (exp_pos (-y)).le
  rw [← mul_assoc,← mul_assoc _ (exp y-1),mul_sub (exp (-y)) (exp y) 1,
    ← exp_add,neg_add_cancel,exp_zero,mul_one] at hm
  exact (mul_comm _ _).trans_le hm |>.trans_eq (mul_comm _ _)

theorem mass_range (h : F.base) (x : ℝ) : δ F x ∈ Icc 0 F.l := by
  have := Copy.total_finite h
  exact ⟨sub_nonneg.mpr ((measureReal_mono (subset_univ _)).trans_eq (Copy.total_mass h)),
    sub_le_self _ measureReal_nonneg⟩

theorem credit_le (h : F.base) (hl : 0.72 ≤ C) (hz : reference F.l F.a z) (hx : x ≤ z)
    (hr : F.R (F.d + F.G*x) ≤ meanLength F.l F.a x -
      (1 - exp (-(F.logTotal.real (Ioi (F.d + F.G*x))))) * second F.l F.a x) :
    C₁ F.l F.a x * δ F x ≤ change F x := by
  let d := δ F x
  let q := exp (-F.l)
  let u := q*(exp d-1)
  let b := second F.l F.a x
  have hl' := Gain.l_pos h
  have hq : 0 ≤ q := (exp_pos _).le
  have hd : d ∈ Icc 0 F.l := mass_range h x
  have hb : 0 ≤ b := (second_bounds _ _ _).1
  have hu : 0 ≤ u := mul_nonneg hq (sub_nonneg.mpr (one_le_exp_iff.mpr hd.1))
  have he : exp (-(F.logTotal.real (Ioi (F.d + F.G*x)))) = q + u := by
    unfold u
    rw [mul_sub,mul_one,add_sub_cancel,← exp_add]
    unfold d δ
    congr 1
    ring
  rw [he] at hr
  have hwu : d*u*b ≤ 0.72*q*(d^2/2) := by
    have hh : F.l * u ≤ d * success F.l := chord hd.1 hd.2 hl'
    have h₀ : success F.l * b ≤ F.l * (0.72*q/2) := quadratic_nonneg h hz hx
    apply le_of_mul_le_mul_left _ hl'
    linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg hd.1 hb),
      mul_le_mul_of_nonneg_left h₀ (sq_nonneg d)]
  have he' : 0.72*q*(d+d^2/2) ≤ 0.72*u := by
    unfold u
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (exp_quadratic hd.1) hq) (by norm_num)
  rw [C₁_eq,success,change,mul_assoc C]
  change (0.72*q-meanLength F.l F.a x+(1-q)*b)*d ≤ C*u-d*F.R (F.d+F.G*x)
  change F.R (F.d + F.G*x) ≤ meanLength F.l F.a x - (1 - (q + u)) * b at hr
  linarith only [hwu,he',mul_le_mul_of_nonneg_right hl hu,mul_le_mul_of_nonneg_left hr hd.1]

end Sharp.Fixed.Central
