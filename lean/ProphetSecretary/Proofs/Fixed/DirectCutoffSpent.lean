module

public import ProphetSecretary.Proofs.Fixed.DirectMarkArea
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
namespace Sharp.Fixed.DirectCheck
open Loss
variable {l a x y z s m : ℝ} {f w : Fn}


/-! Continue the spent price by its tangent below zero. This removes
the negative part with large derivatives from the moving endpoint
argument of fix-num.tex 380–405 without changing any positive excess. -/

def spentExt (l a s : ℝ) := if s < a then s-a else (affine l a).v s

theorem spentExt_pos (hl : 0 < l) (a s : ℝ) (hx : 0 ≤ x) :
    pos (spentExt l a s - x) = pos ((affine l a).v s - x) := by
  unfold spentExt
  split
  next h =>
    rw [pos,pos,max_eq_right (sub_nonpos.mpr ((sub_nonpos.mpr h.le).trans hx)),
      max_eq_right (sub_nonpos.mpr (((Linear.v_sign hl).mpr h.le).trans hx))]
  rfl

private def extI (l t : ℝ) := if t < 0 then t else I l t

private theorem extI_eq (l a : ℝ) : spentExt l a = fun t => extI l (t-a) := by
  funext t
  simp [spentExt,extI,sub_neg,affine]

private theorem extI_deriv (hl : 0 < l) (s : ℝ) :
    HasDerivAt (extI l) (exp (-l*pos s)) s := by
  have hh (t) : HasDerivAt (I l) (exp (-l*t)) t := by
    refine (((((hasDerivAt_id' t).const_mul (-l)).exp).const_sub 1).div_const l).congr_deriv ?_
    field_simp
  rcases lt_trichotomy s 0 with h|rfl|h
  · rw [pos,max_eq_right h.le,mul_zero,exp_zero]
    exact (hasDerivAt_id' s).congr_of_eventuallyEq
      ((eventually_lt_nhds h).mono fun _ ht => ite_eq_left ht)
  · rw [pos,max_self,mul_zero,exp_zero]
    have he (t : ℝ) (ht : t ≤ 0) : extI l t = t := by
      rcases ht.eq_or_lt with rfl|ht
      · simp [extI,I]
      exact ite_eq_left ht
    have hu : HasDerivWithinAt (extI l) 1 (Iic 0) 0 :=
      (hasDerivAt_id' (0:ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun t ht => he t ht) (he _ le_rfl)
    have hv : HasDerivWithinAt (extI l) 1 (Ici 0) 0 := by
      have hd := hh 0
      rw [mul_zero,exp_zero] at hd
      exact hd.hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun _ ht => ite_eq_right (not_lt.mpr ht))
        (ite_eq_right (lt_irrefl _))
    exact (hu.union hv).hasDerivAt (by rw [Iic_union_Ici]; exact Filter.univ_mem)
  rw [pos,max_eq_left h.le]
  exact (hh s).congr_of_eventuallyEq
    ((eventually_gt_nhds h).mono fun _ ht => ite_eq_right ht.not_gt)

theorem spentExt_deriv (hl : 0 < l) (a s : ℝ) :
    HasDerivAt (spentExt l a) (exp (-l*pos (s-a))) s := by
  rw [extI_eq]
  exact ((extI_deriv hl (s-a)).comp s ((hasDerivAt_id' s).sub_const a)).congr_deriv (mul_one _)

theorem spentExt_cutoff (hl : 0 < l) (a s : ℝ) :
    HasDerivAt (fun t => spentExt l t s) (-exp (-l*pos (s-a))) a := by
  simp only [extI_eq]
  exact ((extI_deriv hl (s-a)).comp a ((hasDerivAt_id' a).const_sub s)).congr_deriv
    (by simp)

theorem spentExt_cont (hl : 0 < l) (a : ℝ) : ContinuousOn (spentExt l a) unit :=
  fun s _ => (spentExt_deriv hl a s).continuousAt.continuousWithinAt

theorem spentExt_cross (hl : 0 < l) (hu : l ≤ 0.65) (ha : 0 < a) :
    Mark.Cross (1/3) (spentExt l a) := by
  refine Mark.crossing (spentExt_cont hl a) (g:=fun t => exp (-l*pos (t-a)))
    (fun s _ => spentExt_deriv hl a s) ?_
  intro s hs
  have hh : pos (s-a) ≤ 1 := max_le ((sub_le_self _ ha.le).trans hs.2.le) zero_le_one
  have he := mul_le_of_le_one_right hl.le hh
  linarith only [hu,he,add_one_le_exp (-l*pos (s-a))]

end Sharp.Fixed.DirectCheck
