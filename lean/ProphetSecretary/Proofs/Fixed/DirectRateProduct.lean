module

public import ProphetSecretary.Proofs.Fixed.DirectParameterMoving
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.DirectCheck
open Loss Rank
namespace Parameter
variable {l L a p q d : ℝ} {S : Set ℝ}

structure Smooth (S : Set ℝ) (W : Fn) : Prop where
  slope : ∀ p ∈ S, ∀ q ∈ S, p ≤ q → W q ≤ W p ∧ W p - W q ≤ 1/2*(q-p)
  curv : Upper (1/3) S W

theorem pending_cross (hl : 0 < l) (hu : l ≤ 0.65) (ha : a ∈ Ioo (0:ℝ) 1) :
    Mark.Cross (1/4) (affine l a).U :=
  Mark.crossing (Linear.U_cont hl ha.1) (fun _ hs => Linear.U_deriv hl ha.1 hs.1)
    (fun _ hs => Mark.pending hl (by linarith) ha.1 hs)

theorem exp_diff (hp : 0 ≤ p) (hpq : p ≤ q) (hd : 0 ≤ d) :
    exp (-p*d) - exp (-q*d) ≤ d*(q-p) := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((p-q)*d))
    (exp_pos (-p*d)).le
  rw [← exp_add,show -p*d+(p-q)*d = -q*d by ring] at he
  have hu := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) hd)
  linarith only [he,mul_le_of_le_one_left (mul_nonneg (sub_nonneg.mpr hpq) hd) hu]

theorem exp_upper (hc : Convex ℝ S) (hs : ∀ t ∈ S, 0 ≤ t) (hd : 0 ≤ d) :
    Upper (d^2) S (fun t => exp (-t*d)) := by
  let f := fun t => exp (-t*d) - d^2*t^2/2
  have hf (t) : HasDerivAt f (-d * exp (-t*d) - d^2*t) t := by
    convert (((hasDerivAt_id' t).neg.mul_const d).exp).sub
      (((hasDerivAt_pow 2 t).const_mul (d^2)).div_const 2) using 1
    norm_num
    ring
  refine AntitoneOn.concaveOn_of_deriv hc (f:=f)
    (fun t _ => (hf t).continuousAt.continuousWithinAt)
    (fun t _ => (hf t).differentiableAt.differentiableWithinAt) ?_
  intro r hr t _ hrt
  rw [(hf r).deriv,(hf t).deriv]
  linarith only [mul_le_mul_of_nonneg_left (exp_diff (hs _ (interior_subset hr)) hrt hd) hd]

end Parameter
end Sharp.Fixed.DirectCheck
