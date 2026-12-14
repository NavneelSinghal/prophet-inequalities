module

public import ProphetSecretary.Proofs.Fixed.CheckMomentLength
public import ProphetSecretary.Proofs.Fixed.DirectRowData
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
variable {r h z q : ℝ} {m : RaisedCheck.Cell}

/-- Scalar price tests at a common mark on the upper price schedule. -/
structure Below (l a x r h : ℝ) : Prop where
  pending : r ∈ unit
  spent : h ∈ Icc r 1
  left : (affine l a).U r ≤ x
  right : (affine l a).v h ≤ x

/-- Scalar price tests on the lower schedule. A saturated time of one
also certifies an upper bound. -/
structure Above (l a x r h : ℝ) : Prop where
  pending : r ∈ unit
  spent : h ∈ Icc r 1
  left : r = 1 ∨ x ≤ (affine l a).U r
  right : h = 1 ∨ x ≤ (affine l a).v h

private theorem cut_ge {f : Fn} {m : ℝ} (hm : 0 < m) (hf : MonotoneOn f unit)
    (hc : Mark.Cross m f) (hr : r ∈ unit) (hx : f r ≤ x) :
    r ≤ RaisedCheck.length f x := by
  by_contra! h
  obtain ⟨t,ht,ht'⟩ := exists_between h
  have hh : t ∈ unit := ⟨(RaisedCheck.length_unit _ _).1.trans ht.le,ht'.le.trans hr.2⟩
  have h₁ := hc t hh r hr ht'.le
  have h₂ : f t < x := by linarith only [hx,h₁,mul_pos hm (sub_pos.mpr ht')]
  unfold RaisedCheck.length at ht
  rw [cut_hi hf hh h₂] at ht
  exact ht.not_ge (le_add_of_nonneg_right (intervalIntegral.integral_nonneg hh.2
    fun _ _ => (ind_mem _).1))

theorem Below.lengths (hl : l ∈ Ioc (0:ℝ) 0.65) (ha : a ∈ Ioo (0:ℝ) 1)
    (hc : Below l a x r h) : r ≤ (affine l a).r x ∧ h ≤ (affine l a).h x := by
  have hp := Linear.bellman hl.1 (by linarith [hl.2]) ha
  have hv : ContinuousOn (affine l a).v unit :=
    fun s _ => (Linear.v_deriv hl.1 a s).continuousAt.continuousWithinAt
  exact ⟨cut_ge (by norm_num : (0:ℝ) < 1/4) hp.mono
    (Parameter.pending_cross hl.1 hl.2 ha) hc.pending hc.left,
    cut_ge (by norm_num : (0:ℝ) < 1/3) hp.spent
      (Mark.crossing hv (g:=fun t => 1-l*(affine l a).v t)
        (fun s _ => Linear.v_deriv hl.1 a s)
        (fun _ hs => Mark.spent hl.1 (by linarith [hl.2]) ha.1 hs))
      ⟨hc.pending.1.trans hc.spent.1,hc.spent.2⟩ hc.right⟩

theorem Above.lengths (hl : l ∈ Ioc (0:ℝ) 0.65) (ha : a ∈ Ioo (0:ℝ) 1)
    (hc : Above l a x r h) : (affine l a).r x ≤ r ∧ (affine l a).h x ≤ h := by
  have hp := Linear.bellman hl.1 (by linarith [hl.2]) ha
  constructor
  · rcases hc.left with rfl|e
    · exact (RaisedCheck.length_unit _ _).2
    exact cut_lo hp.mono hc.pending e
  · rcases hc.right with rfl|e
    · exact (RaisedCheck.length_unit _ _).2
    exact cut_lo hp.spent ⟨hc.pending.1.trans hc.spent.1,hc.spent.2⟩ e

/-- In a cell to the right of the root bracket the endpoint tests
may be made at q, with both cutoffs subsequently extended by lo−q. -/
theorem valid (hl : l ∈ Ioc (0:ℝ) 0.65) (ha : a ∈ Ioo (0:ℝ) 1)
    (hq : m.q ∈ Icc 0 (min m.lo z)) (hc : Below l a m.q r h)
    (hr : m.r ∈ unit) (hh : m.h ∈ Icc m.r 1)
    (hp : m.r ≤ r + (m.lo-m.q)) (hv : m.h ≤ max m.r (h + (m.lo-m.q))) :
    m.Valid l a z := by
  obtain ⟨hr',hh'⟩ := hc.lengths hl ha
  exact ⟨hq,hr,hh,hp.trans (add_le_add hr' le_rfl),
    hv.trans (max_le_max le_rfl (add_le_add hh' le_rfl))⟩

theorem lengths_order (hl : l ∈ Ioc (0:ℝ) 0.65) (ha : a ∈ Ioo (0:ℝ) 1) (x : ℝ) :
    (affine l a).r x ≤ (affine l a).h x := by
  have hp := Linear.bellman hl.1 (by linarith [hl.2]) ha
  exact intervalIntegral.integral_mono_on zero_le_one
    (cut_int hp.mono x ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ zero_le_one)
    (cut_int hp.spent x ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ zero_le_one)
    (fun s hs => ind_le (fun h => (hp.order s hs).trans_lt h))

theorem cost_lower (hl : l ∈ Ioc (0:ℝ) 0.65) (ha : a ∈ Ioo (0:ℝ) 1) (hx : 0 ≤ x)
    (hc : Above l a x r h) (hq : q ∈ Icc 0 (exp (-l))) (hb : b ∈ Icc 0 a) :
    cost q b r h ≤ C₁ l a x := by
  rw [C₁_eq hl.1 (by linarith [hl.2]) ha hx]
  obtain ⟨hr,hh⟩ := hc.lengths hl ha
  exact cost_mono hq.1 hq.2 ⟨hb.1,hb.2.trans ha.2.le⟩ (Ioo_subset_Icc_self ha) hb.2
    hc.pending.1 hc.spent.1 hc.spent.2 (RaisedCheck.length_unit _ _).1
    (lengths_order hl ha x) (RaisedCheck.length_unit _ _).2 hr hh

theorem cost_upper (hl : l ∈ Ioc (0:ℝ) 0.65) (ha : a ∈ Ioo (0:ℝ) 1) (hx : 0 ≤ x)
    (hc : Below l a x r h) (hq : exp (-l) ≤ q) (hb : b ∈ Icc a 1) :
    C₁ l a x ≤ cost q b r h := by
  rw [C₁_eq hl.1 (by linarith [hl.2]) ha hx]
  obtain ⟨hr,hh⟩ := hc.lengths hl ha
  exact cost_mono (exp_pos _).le hq (Ioo_subset_Icc_self ha) ⟨ha.1.le.trans hb.1,hb.2⟩ hb.1
    (RaisedCheck.length_unit _ _).1 (lengths_order hl ha x) (RaisedCheck.length_unit _ _).2
    hc.pending.1 hc.spent.1 hc.spent.2 hr hh

end Sharp.Fixed.CheckMoment
