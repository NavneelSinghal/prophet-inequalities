module

public import ProphetSecretary.Proofs.Fixed.DirectRowData
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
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
variable {l L a A r b k x y q G s : ℝ} {f g : Fn} {c : Cells}

namespace Band
open RaisedCheck
variable {d : Band} {m : Cell} {j : Bracket}


/-! Increasing either parameter lowers both prices. For the spent
price the exponential secant works even below the cutoff. -/

theorem prices (hl : 0 < l) (hu : L ≤ 0.65) (ha : 0 < a) (hA : A < 1)
    (hr : l ≤ L) (hb : a ≤ A) (hs : s ∈ unit) :
    (affine L A).U s ≤ (affine l a).U s ∧ (affine L A).v s ≤ (affine l a).v s := by
  have hL := hl.trans_le hr
  constructor
  · have h₁ := (Parameter.pending_smooth hl hu ⟨ha,hb.trans_lt hA⟩ hs).slope
      l (left_mem_Icc.mpr hr) L (right_mem_Icc.mpr hr) hr
    refine le_trans ?_ h₁.1
    refine (Cutoff.derivative_bounds (Cutoff.pending_deriv hL s) ?_
      (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb) hb).1
    intro t ht
    have hh := Cutoff.speed_mem hL hs.1 (ha.trans_le ht.1)
    exact ⟨neg_le_neg hh.2,neg_nonpos.mpr hh.1⟩
  · have he := convexOn_exp.2 (mem_univ (-L*(s-a))) (mem_univ (0:ℝ))
      (div_nonneg hl.le hL.le) (sub_nonneg.mpr (div_le_one_of_le₀ hr hL.le)) (add_sub_cancel _ _)
    simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one] at he
    rw [show (l/L)*(-L*(s-a)) = -l*(s-a) by field_simp] at he
    have he' := exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (sub_le_sub_left hb s) (neg_nonpos.mpr hL.le))
    change (1-exp (-L*(s-A)))/L ≤ (1-exp (-l*(s-a)))/l
    rw [div_le_div_iff₀ hL hl]
    field_simp at he
    rw [mul_comm (s-a) L,← neg_mul,← neg_mul] at he
    linarith only [he,mul_le_mul_of_nonneg_left he' hl.le]

theorem top (hr : r ∈ Icc d.l d.L) (hb : b ∈ Icc d.a d.A) (hs : s ∈ unit) :
    (affine r b).U s ≤ (affine d.l d.a).U s ∧ (affine r b).v s ≤ (affine d.l d.a).v s :=
  prices d.low (hr.2.trans d.high) d.left (hb.2.trans_lt d.right) hr.1 hb.1 hs

theorem bot (hr : r ∈ Icc d.l d.L) (hb : b ∈ Icc d.a d.A) (hs : s ∈ unit) :
    (affine d.L d.A).U s ≤ (affine r b).U s ∧ (affine d.L d.A).v s ≤ (affine r b).v s :=
  prices (d.rate_mem hr).1 d.high (d.alpha_mem hb).1 d.right hr.2 hb.2 hs

end Band
end Sharp.Fixed.DirectCheck
