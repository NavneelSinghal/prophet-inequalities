module

public import ProphetSecretary.Proofs.Windows.StripLivePieceData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two supporting estimates from Node.verify_piece. Writing
d = b P'(t), the tangent numerator N = t + (1-dt)(r-t) satisfies
N(1+d(r-t)) = r + d(1-dt)(r-t)². This gives the upper tangent
for Q directly from the supporting line for the exponential. -/

@[expose] public section
noncomputable section
open Real Set
namespace Sharp.Windows.Strip.Potential
variable {y b M k H A r t E : ℝ}

theorem Q_exp (y b k H A r : ℝ) :
    Q y b k H A r * exp (b*P y k H A r) = r := by
  rw [Q,mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one]

namespace Shape
variable (hs : Shape y b M k H A)
include hs

private theorem rates (ht : t ∈ Icc y 1) :
    b*slope y k A t ∈ Icc (0:ℝ) 1 ∧ b*slope y k A t*t ≤ 1 := by
  have hn := mul_nonneg hs.b_pos.le (hs.slope_mem ht.1).1
  have hu := (mul_le_of_le_one_right hs.b_pos.le (hs.slope_mem ht.1).2).trans hs.b_le
  exact ⟨⟨hn,hu⟩,(mul_le_of_le_one_right hn ht.2).trans hu⟩

private theorem exp_support (ht : y ≤ t) (hr : y ≤ r) :
    exp (b*P y k H A t)*(1+b*slope y k A t*(r-t)) ≤ exp (b*P y k H A r) := by
  have h := mul_le_mul_of_nonneg_left (hs.tangent ht hr) hs.b_pos.le
  rw [mul_add, ← mul_assoc] at h
  refine le_trans ?_ (exp_le_exp.mpr h)
  rw [exp_add]
  exact mul_le_mul_of_nonneg_left (by rw [add_comm]; exact add_one_le_exp _) (exp_pos _).le

theorem exp_tangent (ht : t ∈ Icc y 1) (hr : y ≤ r)
    (he : E ≤ exp (b*P y k H A t)) :
    E*(1+b*slope y k A t*(r-t)) ≤ exp (b*P y k H A r) := by
  obtain ⟨hd,hdt⟩ := hs.rates ht
  have hn : 0 ≤ 1+b*slope y k A t*(r-t) := by
    linarith only [hdt,mul_nonneg hd.1 (hs.y_pos.le.trans hr)]
  exact (mul_le_mul_of_nonneg_right he hn).trans (hs.exp_support ht.1 hr)

theorem Q_tangent (ht : t ∈ Icc y 1) (hr : y ≤ r)
    (he : 0 < E) (he' : E ≤ exp (b*P y k H A t)) :
    Q y b k H A r ≤ (t+(1-b*slope y k A t*t)*(r-t))/E := by
  obtain ⟨hd,hdt⟩ := hs.rates ht
  let d := b*slope y k A t
  let N := t+(1-d*t)*(r-t)
  have ht0 := hs.y_pos.le.trans ht.1
  have hr0 := hs.y_pos.le.trans hr
  have hn : 0 ≤ N := by
    unfold N
    have hd0 : 0 ≤ d := hd.1
    have hdt' : d*t ≤ 1 := hdt
    linarith only [mul_nonneg (sub_nonneg.mpr hdt') hr0, mul_nonneg hd0 (sq_nonneg t)]
  have hid : r ≤ N*(1+d*(r-t)) := by
    unfold N
    have hu : 0 ≤ 1-d*t := sub_nonneg.mpr hdt
    linarith only [mul_nonneg (mul_nonneg (show 0 ≤ d from hd.1) hu) (sq_nonneg (r-t))]
  apply (le_div_iff₀ he).mpr
  apply le_of_mul_le_mul_right _ (exp_pos (b*P y k H A r))
  rw [mul_right_comm, Q_exp]
  have hw := (mul_le_mul_of_nonneg_right hid he.le).trans_eq
    (show N*(1+d*(r-t))*E = N*(E*(1+d*(r-t))) by ring)
  exact hw.trans (mul_le_mul_of_nonneg_left (hs.exp_tangent ht hr he') hn)

theorem Q_mono : MonotoneOn (Q y b k H A) (Icc y 1) := by
  intro r hr t ht hrt
  have hh := hs.Q_tangent ht hr.1 (exp_pos _) le_rfl
  refine hh.trans ?_
  rw [Q, exp_neg, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hs.rates ht).2)
      (sub_nonpos.mpr hrt))) (exp_pos _).le

end Shape
end Sharp.Windows.Strip.Potential
