module

public import ProphetSecretary.Proofs.Fixed.DirectCutoffIntegral
public import ProphetSecretary.Proofs.Fixed.DirectSmooth
public import ProphetSecretary.Proofs.Fixed.DirectMark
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
namespace Sharp.Fixed.DirectCheck.Cutoff
open Loss Parameter
variable {l a A x y z s m p q ρ : ℝ} {f g : Fn}


/-! Combining the cutoff estimates of fix-num.tex 413–425. Since
l ≤ 0.65, exp(-l a) ≥ 1-l a ≥ 0.35 implies l exp(l a) ≤ 2.
Consequently 2(1-cplus)+1+8l is less than seven. -/

open Rank

private theorem u_upper (hl : l ∈ Ioc (0:ℝ) 0.65) (ha : Icc a A ⊆ Ioo (0:ℝ) 1) :
    Upper 2 (Icc a A) (u l) := by
  have hd (t) : HasDerivAt (u l) (exp (l*t)) t := by
    refine (((((hasDerivAt_id' t).const_mul l).exp).sub_const 1).div_const l).congr_deriv ?_
    have := hl.1
    field_simp
  apply upper_deriv hd
  intro p hp q hq hpq
  have hh : l*exp (l*q) ≤ 2 := by
    have hu := mul_le_of_le_one_right hl.1.le (ha hq).2.le
    have he := add_one_le_exp (-(l*q))
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at he
    have hv : l ≤ 2*(-(l*q)+1) := by linarith only [hu,hl.2]
    linarith only [he,mul_le_mul_of_nonneg_right hv (exp_pos (l*q)).le]
  have hw := mul_le_mul_of_nonneg_right (add_one_le_exp (l*p-l*q)) (exp_pos (l*q)).le
  rw [← exp_add,sub_add_cancel] at hw
  linarith only [hw,mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hpq)]

private theorem at_one (hl : 0 < l) : Upper 1 (Icc a A) (fun t => (affine l t).U 1) := by
  apply upper_deriv (pending_deriv hl 1)
  intro p hp q hq hpq
  linarith only [speed_diff hl zero_le_one hpq]

private theorem point (hl : l ∈ Ioc (0:ℝ) 0.65) (ha : Icc a A ⊆ Ioo (0:ℝ) 1)
    (hz : z ∈ unit) (hx : x ∈ unit) (d : ℝ) :
    Upper 7 (Icc a A) (fun t => base l t + l * (value l t (l*z) x - d)) := by
  have hs : Convex ℝ (Icc a A) := convex_Icc _ _
  refine (upper_iff hs).mpr ?_
  intro p hp q hq hpq α β hα hβ he
  have h₁ := (upper_iff hs).mp (u_upper hl ha) p hp q hq hpq α β hα hβ he
  have h₂ := (upper_iff hs).mp (at_one hl.1) p hp q hq hpq α β hα hβ he
  have h₃ := (upper_iff hs).mp (integral hl ha (mul_nonneg hl.1.le hz.1) hx.1)
    p hp q hq hpq α β hα hβ he
  have ht : 2*(1-cplus)+1+8*l ≤ 7 := by unfold cplus; linarith only [hl.2]
  have hw : 0 ≤ α*β*(q-p)^2/2 := by positivity
  unfold base value
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1-cplus by unfold cplus; norm_num),
    h₂,mul_le_mul_of_nonneg_left h₃ hl.1.le,mul_le_mul_of_nonneg_right ht hw,
    congrArg (· * (l*(cplus*success (l*z)*x-d)-cplus)) he]

end Sharp.Fixed.DirectCheck.Cutoff

namespace Sharp.Fixed.DirectCheck
open Loss Parameter
variable {l a A : ℝ}

theorem cutoff (c : Cells) (hl : l ∈ Ioc (0:ℝ) 0.65) (ha : Icc a A ⊆ Ioo (0:ℝ) 1) :
    Upper 7 (Icc a A) (fun b => direct l b c.D) := by
  refine direct_upper (l:=fun _ => l) (a:=fun b => b) c (convex_Icc _ _) ?_
    (fun _ hz _ hx => Cutoff.point hl ha hz hx _)
  intro t ht
  exact ⟨hl.1,(ha ht).1,curve_time hl (ha ht),fun _ hρ =>
    mark hl.1 hl.2 (ha ht).1 hρ,curve_rank hl (ha ht)⟩

end Sharp.Fixed.DirectCheck
