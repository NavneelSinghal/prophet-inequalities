module

public import ProphetSecretary.Proofs.Fixed.CertData
import all ProphetSecretary.Proofs.Fixed.RaisedCheck
import Mathlib.Tactic.Linarith

/-! A bracket for the reference mark from strict signs of the two
one-sided costs. The two duration pairs are rounded in opposite directions. -/

@[expose] public section
open Real Set
namespace Sharp.Fixed.Cert
open IID.Middle DirectCheck

structure Root where
  rl : ℤ
  hl : ℤ
  ru : ℤ
  hu : ℤ

def Box.qUpper (d : Box) : ℤ := (Q.exact (-d.l.lo)).ex.hi

theorem root_of_cost {d : Box} {w : Root} {l a z : ℝ} (hd : d.ok = true)
    (hlo : 0 ≤ d.z.lo) (hhi : 0 ≤ d.z.hi)
    (hq : 0 ≤ d.q) (hex : (Q.exact (-d.l.hi)).expOK = true)
    (hex' : (Q.exact (-d.l.lo)).expOK = true)
    (hab : CheckMoment.Above (Q.val d.l.hi) (Q.val d.a.hi)
      (Q.val d.z.lo) (Q.val w.rl) (Q.val w.hl))
    (hbe : CheckMoment.Below (Q.val d.l.lo) (Q.val d.a.lo)
      (Q.val d.z.hi) (Q.val w.ru) (Q.val w.hu))
    (hpos : 0 < CheckMoment.cost (Q.val d.q) (Q.val d.a.lo) (Q.val w.rl) (Q.val w.hl))
    (hneg : CheckMoment.cost (Q.val d.qUpper) (Q.val d.a.hi) (Q.val w.ru) (Q.val w.hu) < 0)
    (hl : d.l.Holds l) (ha : d.a.Holds a) (hr : centralRange l a)
    (hz : reference l a z) : d.z.Holds z := by
  let D := d.band hd
  have hh : l ∈ Icc D.l D.L := hl
  have hh' : a ∈ Icc D.a D.A := ha
  have hp := ((Q.exact_holds (-d.l.hi)).ex hex).1
  have hn := ((Q.exact_holds (-d.l.lo)).ex hex').2
  rw [Q.val_neg] at hp hn
  have hc : Q.val d.q ∈ Icc 0 (exp (-D.L)) :=
    ⟨Q.val_zero.symm.trans_le (Q.val_le.mpr hq),hp⟩
  have hl' : 0 ≤ Q.val d.z.lo := Q.val_zero.symm.trans_le (Q.val_le.mpr hlo)
  have hu' : 0 ≤ Q.val d.z.hi := Q.val_zero.symm.trans_le (Q.val_le.mpr hhi)
  have pl := hpos.trans_le (CheckMoment.band_lower hh hh' hl' hab hc)
  have pu := lt_of_le_of_lt (CheckMoment.band_upper hh hh' hu' hbe
    (show exp (-D.l) ≤ Q.val d.qUpper from hn)) hneg
  have hm := RaisedCheck.C₁_anti (Loss.Linear.bellman (D.rate_mem hh).1
    (by linarith only [hr.1.2] : l < 1) (D.alpha_mem hh'))
  constructor
  · exact (lt_of_not_ge (fun h => pl.not_ge ((hm h).trans_eq hz.2.1))).le
  · exact (lt_of_not_ge (fun h => pu.not_ge (hz.2.1.symm.trans_le (hm h)))).le

end Sharp.Fixed.Cert
