module

public import ProphetSecretary.Proofs.Fixed.CheckMomentCredit
public import ProphetSecretary.Proofs.Fixed.DirectRowMoment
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
open RaisedCheck (Cell)
variable {d : Band} {m : Cell} {t : Tangent} {z G k w p q y B B' : ℝ}

/-! The scalar calculation for one trial in raised.cpp. The same
lower estimate w for the root is used in the extension of durations
and in the right endpoint credit. The positive profile includes the
pair allowance before multiplication by the bin coefficient. -/

def charge (d : Band) (m : Cell) (j : Band.Bracket) (l k : ℝ) :=
  (1/2+k/12) * (d.prof m j + if 1/2 ≤ m.r then 0 else d.L/120) -
    d.neg m + (1-exp (k-l))*d.late m

def benefit (d : Band) (m : Cell) (w q p r h : ℝ) :=
  if m.hi ≤ w then pos (cost q d.a r h) / p else 0

/-- All tests on a cell use prices and scalar moments only. The
contribution to the running credit may be rounded down or capped. -/
structure Test (d : Band) (w q p l a z G k : ℝ) (t : Tangent) (m : Cell)
    (j : Band.Bracket) (r h R H B B' : ℝ) : Prop where
  width : m.lo ≤ m.hi
  root : m.q ∈ Icc 0 (min m.lo w)
  low : Below d.l d.a m.q r h
  pending : m.r ∈ unit
  spent : m.h ∈ Icc m.r 1
  extendU : m.r ≤ r + (m.lo-m.q)
  extendV : m.h ≤ max m.r (h + (m.lo-m.q))
  high : m.hi ≤ w → Above d.L d.A m.hi R H
  bracket : j.Valid d.L d.A m.hi
  score : 0.000001 ≤ t.line l a (cap l a z) G k true m.lo + B - charge d m j l k
  update : B' ≤ B + (m.hi-m.lo)*benefit d m w q p R H

theorem Test.sound {j : Band.Bracket} {r h R H : ℝ}
    (hl : l ∈ Icc d.l d.L) (ha : a ∈ Icc d.a d.A) (hz : reference l a z)
    (hk : k ∈ Ioc 0 l) (hw : w ≤ z) (hq : q ∈ Icc 0 (exp (-d.L))) (hp : success k ≤ p)
    (hc : Test d w q p l a z G k t m j r h R H B B') :
    m.Valid l a z ∧
    0.000001 ≤ t.line l a (cap l a z) G k true m.lo + B - RaisedCheck.debit m l a k ∧
    B' ≤ B + (m.hi-m.lo)*RaisedCheck.gain l a z k m.hi := by
  have hm : m.Valid d.l d.a z := valid ⟨d.low,(hl.1.trans hl.2).trans d.high⟩
    ⟨d.left,(ha.1.trans ha.2).trans_lt d.right⟩
    ⟨hc.root.1,hc.root.2.trans (min_le_min le_rfl hw)⟩ hc.low hc.pending hc.spent
    hc.extendU hc.extendV
  have hd := Band.raised_debit_le hl ha hk hm hc.bracket hc.width
  have hx : 0 ≤ m.hi := (hm.qmem.1.trans (le_min_iff.mp hm.qmem.2).1).trans hc.width
  have hu := gain_lower hl ha hx hz hw hk.1 hp hc.high hq
  exact ⟨valid_transfer hl ha hm,hc.score.trans (sub_le_sub le_rfl hd),
    hc.update.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hc.width)))⟩

/-- Moving through the mark cells in reverse order. -/
inductive Trial (d : Band) (w q p l a z G k : ℝ) (t : Tangent) : ℝ → ℝ → Prop
  | last (m : Cell) (j : Band.Bracket) (r h R H B' : ℝ) (endpt : m.hi = 1)
      (test : Test d w q p l a z G k t m j r h R H 0 B') :
      Trial d w q p l a z G k t m.lo B'
  | step (m : Cell) (j : Band.Bracket) (r h R H B B' : ℝ)
      (tail : Trial d w q p l a z G k t m.hi B)
      (test : Test d w q p l a z G k t m j r h R H B B') :
      Trial d w q p l a z G k t m.lo B'

theorem sweep (hl : l ∈ Icc d.l d.L) (ha : a ∈ Icc d.a d.A) (hz : reference l a z)
    (hk : k ∈ Ioc 0 l) (hw : w ≤ z) (hq : q ∈ Icc 0 (exp (-d.L))) (hp : success k ≤ p)
    (ht : Trial d w q p l a z G k t y B) :
    RaisedCheck.Sweep l a z G k t y B := by
  induction ht with
  | last m j r h R H B' hend hc =>
    obtain ⟨hm,hd,hu⟩ := hc.sound hl ha hz hk hw hq hp
    exact .last m B' hend hc.width hm hd hu
  | step m j r h R H B B' _ hc ih =>
    obtain ⟨hm,hd,hu⟩ := hc.sound hl ha hz hk hw hq hp
    exact .step m B B' ih hc.width hm hd hu

def Checks := ∀ (l a z G : ℝ), centralRange l a → reference l a z → scale l a z G →
    ∀ k ∈ Ioc 0 l, ∃ (d : Band) (w q p : ℝ) (t : Tangent) (B : ℝ),
      l ∈ Icc d.l d.L ∧ a ∈ Icc d.a d.A ∧ w ≤ z ∧ q ∈ Icc 0 (exp (-d.L)) ∧
      success k ≤ p ∧ t.valid l a k ∧ Monotone (t.line l a (cap l a z) G k true) ∧
      Trial d w q p l a z G k t 0 B

theorem reduction (hc : Checks) : Central.Comparison := by
  apply RaisedCheck.reduction
  intro l a z G hr hz hs k hk
  obtain ⟨d,w,q,p,t,B,hl,ha,hw,hq,hp,hv,hm,ht⟩ := hc l a z G hr hz hs k hk
  exact ⟨t,hv,hm,B,sweep hl ha hz hk hw hq hp ht⟩

end Sharp.Fixed.CheckMoment
