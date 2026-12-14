module

public import ProphetSecretary.Proofs.Fixed.DirectCheckCorner

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.DirectCheck
open Loss Rank
/-! The direct integral argument in fix-num.tex:286–476, conditional on
the five curvature estimates and scalar bounds from each box. The debit
step function is shared by all four corners of a box. -/
variable {l L a A r b G q : ℝ} {c : Cells}

/-- On each rate bin the same tangent applies throughout the box.
The upper bounds on the sum of the two loss terms are per mark cell.
The tangent is tested only at the left endpoint. -/
def Row (r b G k : ℝ) (c : Cells) : Prop :=
  ∃ (t : Tangent) (top : ℕ → ℝ), t.valid r b k ∧
    Monotone (t.line r b (cap r b 0) G k false) ∧
    ∀ i < c.n,
      (∀ x ∈ c.band i, (affine r b).L r k x + (affine r b).pair r (cap r b 0) x ≤ top i) ∧
      success k * (top i - t.line r b (cap r b 0) G k false (c.edge i)) ≤ c.loss i

theorem row_debit {k : ℝ} (hk : k ∈ Ioc 0 r) (ht : Row r b G k c) :
    ∃ t, debit r b G k c.D t := by
  obtain ⟨t,top,hv,hm,hu⟩ := ht
  refine ⟨t,hv,hm,fun x hx => ?_⟩
  obtain ⟨i,hi,hx'⟩ := c.cover hx
  have hp : 0 ≤ success k := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hk.1.le))
  exact (mul_le_mul_of_nonneg_left (sub_le_sub ((hu i hi).1 x hx') (hm hx'.1)) hp).trans
    ((hu i hi).2.trans (c.le_D hi hx'))

def penalty (l L a A : ℝ) := (5*(L-l)^2 + 7*(A-a)^2)/8

structure Box (l L a A : ℝ) (c : Cells) (q : ℝ) : Prop where
  rate : ∀ b ∈ Icc a A, Upper 5 (Icc l L) (fun r => direct r b c.D)
  cutoff : ∀ r ∈ ({l,L} : Set ℝ), Upper 7 (Icc a A) (fun b => direct r b c.D)
  curve : ∀ r ∈ ({l,L} : Set ℝ), ∀ b ∈ ({a,A} : Set ℝ), Curve r b
  data : ∀ r ∈ ({l,L} : Set ℝ), ∀ b ∈ ({a,A} : Set ℝ), Corner r b c q
  margin : 0.000001 < q - penalty l L a A

theorem box_lower (hr : r ∈ Icc l L) (hb : b ∈ Icc a A) (h : Box l L a A c q) :
    0.000001 < direct r b c.D := by
  have h₁ := hr.1.trans hr.2
  have h₂ := hb.1.trans hb.2
  have hw (u : ℝ) (hu : u ∈ ({l,L} : Set ℝ)) :
      q - 7*(A-a)^2/8 ≤ direct u b c.D := by
    have hc (v : ℝ) (hv : v ∈ ({a,A} : Set ℝ)) :=
      corner (h.curve u hu v hv) (h.data u hu v hv)
    exact secant (f := fun b => direct u b c.D) (s := Icc a A) (h.cutoff u hu) ⟨le_rfl,h₂⟩ ⟨h₂,le_rfl⟩ hb (by norm_num)
      (hc a (by simp)) (hc A (by simp))
  have hs := secant (f := fun r => direct r b c.D) (s := Icc l L) (h.rate b hb) ⟨le_rfl,h₁⟩ ⟨h₁,le_rfl⟩ hr (by norm_num)
    (hw l (by simp)) (hw L (by simp))
  refine h.margin.trans_le (le_trans (le_of_eq ?_) hs)
  unfold penalty
  ring

theorem certify (hr : r ∈ Icc l L) (hb : b ∈ Icc a A) (h : Box l L a A c q)
    (ht : ∀ k ∈ Ioc 0 r, Row r b G k c) :
    ∃ D : Fn, Windows.steps D ∧ (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ D x) ∧
      (∀ k ∈ Ioc 0 r, ∃ t, debit r b G k D t) ∧ 0.000001 < direct r b D :=
  ⟨c.D,c.steps,c.D_nonneg,fun k hk => row_debit hk (ht k hk),box_lower hr hb h⟩

end Sharp.Fixed.DirectCheck
