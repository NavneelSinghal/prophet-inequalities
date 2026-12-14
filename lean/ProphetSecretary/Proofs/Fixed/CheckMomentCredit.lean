module

public import ProphetSecretary.Proofs.Fixed.CheckMomentCell
public import ProphetSecretary.Proofs.Fixed.DirectRowOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.CheckMoment
open Loss

variable {l a x s b : ℝ}
open DirectCheck
variable {d : Band} {r h z q p k w : ℝ}

theorem band_lower (hl : l ∈ Icc d.l d.L) (ha : a ∈ Icc d.a d.A) (hx : 0 ≤ x)
    (hc : Above d.L d.A x r h) (hq : q ∈ Icc 0 (exp (-d.L))) :
    cost q d.a r h ≤ C₁ l a x := by
  refine cost_lower (d.rate_mem hl) (d.alpha_mem ha) hx
    ⟨hc.pending,hc.spent,?_,?_⟩
    ⟨hq.1,hq.2.trans (exp_le_exp.mpr (neg_le_neg hl.2))⟩ ⟨d.left.le,ha.1⟩
  · exact hc.left.imp_right (fun he => he.trans (Band.bot hl ha hc.pending).1)
  · exact hc.right.imp_right (fun he => he.trans (Band.bot hl ha
      ⟨hc.pending.1.trans hc.spent.1,hc.spent.2⟩).2)

theorem band_upper (hl : l ∈ Icc d.l d.L) (ha : a ∈ Icc d.a d.A) (hx : 0 ≤ x)
    (hc : Below d.l d.a x r h) (hq : exp (-d.l) ≤ q) :
    C₁ l a x ≤ cost q d.A r h := by
  exact cost_upper (d.rate_mem hl) (d.alpha_mem ha) hx ⟨hc.pending,hc.spent,
    (Band.top hl ha hc.pending).1.trans hc.left,
    (Band.top hl ha ⟨hc.pending.1.trans hc.spent.1,hc.spent.2⟩).2.trans hc.right⟩
    ((exp_le_exp.mpr (neg_le_neg hl.1)).trans hq) ⟨ha.2,d.right.le⟩

private theorem nonneg (hl : l ∈ Ioc (0:ℝ) 0.65) (ha : a ∈ Ioo (0:ℝ) 1)
    (hx : 0 ≤ x) (hz : reference l a z) (hxz : x ≤ z) : 0 ≤ C₁ l a x := by
  have ht : l < 1 := hl.2.trans_lt (by norm_num)
  have he := C₁_eq hl.1 ht ha hz.1.le
  rw [hz.2.1] at he
  rw [C₁_eq hl.1 ht ha hx]
  have hp := Linear.bellman hl.1 ht ha
  have hm {f : Fn} (hf : MonotoneOn f unit) :
      RaisedCheck.length f x ≤ RaisedCheck.length f z :=
    intervalIntegral.integral_mono_on zero_le_one
      (cut_int hf x ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ zero_le_one)
      (cut_int hf z ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ zero_le_one)
      (fun _ _ => ind_le (fun h => h.trans_le hxz))
  exact he.trans_le (cost_mono (exp_pos _).le le_rfl (Ioo_subset_Icc_self ha)
    (Ioo_subset_Icc_self ha) le_rfl (RaisedCheck.length_unit _ _).1 (lengths_order hl ha z)
    (RaisedCheck.length_unit _ _).2 (RaisedCheck.length_unit _ _).1 (lengths_order hl ha x)
    (RaisedCheck.length_unit _ _).2 (hm hp.mono) (hm hp.spent))

/-- The nonnegative credit accumulated at a cell's right endpoint. The
root may be rounded down and the charge divided by an upper bound on
the success probability. -/
theorem gain_lower (hl : l ∈ Icc d.l d.L) (ha : a ∈ Icc d.a d.A) (hx : 0 ≤ x)
    (hz : reference l a z) (hw : w ≤ z) (hk : 0 < k) (hp : success k ≤ p)
    (hc : x ≤ w → Above d.L d.A x r h) (hq : q ∈ Icc 0 (exp (-d.L))) :
    (if x ≤ w then pos (cost q d.a r h) / p else 0) ≤ RaisedCheck.gain l a z k x := by
  have hs : 0 < success k := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hk))
  have hn := nonneg (d.rate_mem hl) (d.alpha_mem ha) hx hz
  unfold RaisedCheck.gain
  split
  next h =>
    have hh := h.trans hw
    rw [ite_eq_left hh]
    exact div_le_div₀ (hn hh) (max_le (band_lower hl ha hx (hc h) hq) (hn hh)) hs hp
  split
  next h => exact div_nonneg (hn h) hs.le
  exact le_rfl

end Sharp.Fixed.CheckMoment
