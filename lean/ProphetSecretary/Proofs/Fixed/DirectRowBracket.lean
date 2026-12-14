module

public import ProphetSecretary.Proofs.Fixed.DirectRowOrder
import all ProphetSecretary.Proofs.Fixed.RaisedCheckLoss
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


attribute [local instance] uniform_prob

private theorem cmp {u v : Schedule} {w : Pair} (h : v.α ≤ u.α)
    (ht : w.1 ∈ unit) : live u w ≤ live v w := by
  apply ind_le
  intro he
  refine he.trans ?_
  unfold Schedule.stop
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · exact sub_le_self _ ht.1
  · exact False.elim (h₁ (h₂.trans h))
  exact le_rfl

theorem envelope_le (hr : r ∈ Icc d.l d.L) (hb : b ∈ Icc d.a d.A) (hk : k ∈ Ioc 0 r)
    (m : Cell) :
    (∫ w, eval (affine r b) (envelope m r k) w ∂timeLaw) ≤ d.raw m r k := by
  let p := affine r b
  let u := plan d.L d.A d.a
  let v := plan d.l d.a d.A
  let P : Term := fun w => pos (m.hi-w.2)
  let N : Term := fun w => pos (earlier m.r m.h w.1.1 w.1.2 - 0) * pos (m.lo-w.2)
  let T : Term := fun w => pos (earlier m.r m.h w.1.1 w.1.2 - 1/2) * pos (m.hi-w.2)
  let θ := 1/2+k/12
  let e := 1-exp (k-r)
  have hl := (d.rate_mem hr).1
  have ha := (d.alpha_mem hb).1
  have hL := hl.trans_le hr.2
  have hA := ha.trans_le hb.2
  have hi := RaisedCheck.eval_int (p:=p) (Linear.U_cont hl ha)
    (fun s _ => (Linear.v_deriv hl b s).continuousAt.continuousWithinAt)
    (f:=envelope m r k) (by unfold envelope earlier pos; fun_prop)
  have hP := RaisedCheck.eval_int (p:=u) (Linear.U_cont hL hA)
    (fun s _ => (Linear.v_deriv hL d.A s).continuousAt.continuousWithinAt)
    (f:=P) (by unfold P pos; fun_prop)
  have hN := RaisedCheck.eval_int (p:=v) (Linear.U_cont d.low d.left)
    (fun s _ => (Linear.v_deriv d.low d.a s).continuousAt.continuousWithinAt)
    (f:=N) (by unfold N earlier pos; fun_prop)
  have hT := RaisedCheck.eval_int (p:=u) (Linear.U_cont hL hA)
    (fun s _ => (Linear.v_deriv hL d.A s).continuousAt.continuousWithinAt)
    (f:=T) (by unfold T earlier pos; fun_prop)
  change _ ≤ θ*(∫ w, eval u P w ∂timeLaw) - (∫ w, eval v N w ∂timeLaw) +
    e*(∫ w, eval u T w ∂timeLaw)
  have hPN : Integrable (fun w => θ * eval u P w - eval v N w) timeLaw := (hP.const_mul θ).sub hN
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_sub (hP.const_mul θ) hN,
    ← integral_add hPN (hT.const_mul e)]
  refine integral_mono_ae hi (((hP.const_mul θ).sub hN).add (hT.const_mul e)) ?_
  unfold timeLaw uniform
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with w hw
  have hs : 1-w.2 ∈ unit := one_sub_mem (Ioc_subset_Icc_self hw.2)
  have hz : w.1 ∈ unit := Ioc_subset_Icc_self hw.1
  have h₁ : live v w ≤ live p w := cmp hb.2 hz
  have h₂ : live p w ≤ live u w := cmp hb.1 hz
  have hu : u.W w.1 w.2 ≤ p.W w.1 w.2 := by
    unfold Schedule.W
    split
    · exact (bot hr hb hs).1
    exact (bot hr hb hs).2
  have hv : p.W w.1 w.2 ≤ v.W w.1 w.2 := by
    unfold Schedule.W
    split
    · exact (top hr hb hs).1
    exact (top hr hb hs).2
  let B := earlier m.r m.h w.1 w.2
  have hn : 0 ≤ B := le_max_right _ _
  have hx : live p w * pos (m.hi-p.W w.1 w.2) ≤ live u w * pos (m.hi-u.W w.1 w.2) :=
    mul_le_mul h₂ (max_le_max (sub_le_sub_left hu _) le_rfl) (le_max_right _ _) (ind_mem _).1
  have hy : live v w * pos (m.lo-v.W w.1 w.2) ≤ live p w * pos (m.lo-p.W w.1 w.2) :=
    mul_le_mul h₁ (max_le_max (sub_le_sub_left hv _) le_rfl) (le_max_right _ _) (ind_mem _).1
  have he : 0 ≤ e := sub_nonneg.mpr (exp_le_one_iff.mpr (sub_nonpos.mpr hk.2))
  have hθ : 0 ≤ θ := by unfold θ; linarith only [hk.1]
  change live p w * (θ * pos (m.hi-p.W w.1 w.2) - B * pos (m.lo-p.W w.1 w.2) +
      e * (pos (B-1/2)*pos (m.hi-p.W w.1 w.2))) ≤
    θ * (live u w * pos (m.hi-u.W w.1 w.2)) -
    live v w * (pos (B-0) * pos (m.lo-v.W w.1 w.2)) +
    e * (live u w * (pos (B-1/2)*pos (m.hi-u.W w.1 w.2)))
  rw [sub_zero,show pos B = B from max_eq_left hn]
  linarith only [mul_le_mul_of_nonneg_left hx hθ,mul_le_mul_of_nonneg_left hy hn,
    mul_le_mul_of_nonneg_left hx (mul_nonneg he (show 0 ≤ pos (B-1/2) from le_max_right _ _))]

end Band
end Sharp.Fixed.DirectCheck
