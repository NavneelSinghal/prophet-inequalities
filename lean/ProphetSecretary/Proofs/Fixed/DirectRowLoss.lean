module

public import ProphetSecretary.Proofs.Fixed.DirectRowMoment
import all ProphetSecretary.Proofs.Fixed.RaisedCheckLoss
import all ProphetSecretary.Proofs.Fixed.RaisedCheckLengths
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
variable {H : ℝ}

private theorem lower {w u : ℝ} (hc : Mark.Cross u f) (hu : 0 < u)
    (hw : w ∈ unit) (hx : f w ≤ x) : w ≤ RaisedCheck.length f x := by
  have ht : StrictMonoOn f unit := fun _ hs _ ht h => sub_pos.mp
    ((mul_pos hu (sub_pos.mpr h)).trans_le (hc _ hs _ ht h.le))
  exact RaisedCheck.lower ht.monotoneOn hw fun _ hs =>
    (ht ⟨hs.1,hs.2.le.trans hw.2⟩ hw hs.2).trans_le hx

private theorem pair (hr : r ∈ Icc d.l d.L) (hb : b ∈ Icc d.a d.A)
    (hH : cap r b 0 ≤ H) (hx : m.lo ≤ x)
    (h₁ : m.r ≤ (affine r b).r x) (h₂ : m.h ≤ (affine r b).h x) :
    (affine r b).pair r (cap r b 0) x ≤ d.pen m H := by
  have ha := d.alpha_mem hb
  have hu := (hb.1.trans hb.2).trans d.right.le
  have hn := sub_nonneg.mpr (pow_le_one₀ d.left.le hu (n:=2))
  have hh : 0 ≤ (1-d.a^2)/2*pos (1/2-m.h) + pos (1/2-d.a)^2/4 :=
    add_nonneg (mul_nonneg (by positivity) (le_max_right _ _)) (by positivity)
  have he : pos (1/2-b) ≤ pos (1/2-d.a) :=
    max_le_max (sub_le_sub_left hb.1 _) le_rfl
  have hl := (d.rate_mem hr).1.trans_le hr.2
  unfold Schedule.pair pen
  split_ifs with h h' h'
  · exact le_rfl
  · exact add_nonneg (by positivity) (mul_nonneg (le_max_right _ _) hh)
  · exact False.elim (h (h'.trans h₁))
  refine add_le_add (by linarith only [hr.2]) (le_trans (mul_le_mul_of_nonneg_left ?_
    (le_max_right _ _)) (mul_le_mul_of_nonneg_right (max_le_max (sub_le_sub hH hx) le_rfl) hh))
  refine add_le_add (mul_le_mul ?_ (max_le_max (sub_le_sub_left h₂ _) le_rfl)
    (le_max_right _ _) (by positivity)) ?_
  · exact div_le_div_of_nonneg_right
      (sub_le_sub_left (pow_le_pow_left₀ d.left.le hb.1 2) _) (by norm_num)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_right _ _) he 2) (by norm_num)

theorem loss_le (hr : r ∈ Icc d.l d.L) (hb : b ∈ Icc d.a d.A)
    (hk : k ∈ Ioc 0 r) (hH : cap r b 0 ≤ H)
    (hm : d.Valid m) (hj : j.Valid d.L d.A m.hi) (hx : x ∈ Icc m.lo m.hi) :
    (affine r b).L r k x + (affine r b).pair r (cap r b 0) x ≤
      d.score m j r k + d.pen m H := by
  let p := affine r b
  have hl := d.rate_mem hr
  have ha := d.alpha_mem hb
  have hp := Linear.bellman hl.1 (hl.2.trans_lt (by norm_num)) ha
  have hh : m.h ∈ unit := ⟨hm.pending.1.trans hm.spent.1,hm.spent.2⟩
  have h₁ : m.r ≤ p.r x := lower (Parameter.pending_cross hl.1 hl.2 ha)
    (by norm_num) hm.pending ((top hr hb hm.pending).1.trans (hm.U.trans hx.1))
  have hv : ContinuousOn p.v unit := fun s _ =>
    (Linear.v_deriv hl.1 b s).continuousAt.continuousWithinAt
  have hs : Mark.Cross (1/3) p.v := Mark.crossing hv (g:=fun t => 1-r*p.v t)
    (fun s _ => Linear.v_deriv hl.1 b s)
    (fun _ hs => Mark.spent hl.1 (hl.2.trans (by norm_num)) ha.1 hs)
  have h₂ : m.h ≤ p.h x := lower hs (by norm_num) hh ((top hr hb hh).2.trans (hm.v.trans hx.1))
  refine add_le_add (le_trans ?_ ((envelope_le hr hb hk m).trans
    (raw_le hr hb hk hm hj (hx.1.trans hx.2)))) (pair hr hb hH hx.1 h₁ h₂)
  have hi := RaisedCheck.eval_int hp.cont hv
    (f:=loss p r k x) (by unfold loss earlier multiplier pos; fun_prop)
  have hj' := RaisedCheck.eval_int hp.cont hv
    (f:=envelope m r k) (by unfold envelope earlier pos; fun_prop)
  have he : p.L r k x = ∫ w, eval p (loss p r k x) w ∂timeLaw := by
    have h0 := average_eq (p:=p) (f:=fun u t => loss p r k x ((u,t),p.W u t))
      hi (fun _ _ _ => rfl)
    rw [← h0]
    unfold Schedule.L Schedule.average
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le zero_le_one]
    intro u hu
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (stop_mem p hu).1]
    intro t ht
    have ht' : t ∈ unit := ⟨ht.1,ht.2.trans (stop_mem p hu).2⟩
    dsimp only
    rw [RaisedCheck.duration hp.mono hp.spent hp.order x hu ht']
    rfl
  refine he.trans_le (integral_mono hi hj' ?_)
  intro w
  apply mul_le_mul_of_nonneg_left _ (ind_mem _).1
  have hb' : earlier m.r m.h w.1 w.2 ≤ earlier (p.r x) (p.h x) w.1 w.2 :=
    max_le_max (sub_le_sub (max_le_max h₁ (min_le_min h₂ le_rfl)) le_rfl) le_rfl
  exact (mul_le_mul_of_nonneg_left (RaisedCheck.mult_anti hk.2 hb')
    (show 0 ≤ pos (x-p.W w.1 w.2) from le_max_right _ _)).trans
    (RaisedCheck.estimate (le_max_right _ _) hk hx)

end Band
end Sharp.Fixed.DirectCheck
