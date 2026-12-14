module

public import ProphetSecretary.Proofs.Fixed.CheckMomentSweep
public import ProphetSecretary.Proofs.IID.MiddleElementary
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section
open Real Set
namespace Sharp.Fixed.Cert
open IID.Middle DirectCheck

structure Box where
  l : Q
  a : Q
  z : Q

structure Bin where
  k : Q
  w : ℤ

structure Node where
  x : ℤ
  y : ℤ
  r : ℤ
  h : ℤ
  r0 : ℤ
  h0 : ℤ
  ru : ℤ
  ru' : ℤ
  hu : ℤ
  hu' : ℤ

def Box.ok (d : Box) : Bool :=
  decide (0 < d.l.lo ∧ d.l.hi ≤ 65*10^38 ∧ 0 < d.a.lo ∧ d.a.hi < Q.scale)

def Box.q (d : Box) : ℤ := (Q.exact (-d.l.hi)).ex.lo
def Bin.p (t : Bin) : ℤ := Q.scale - (Q.exact (-t.k.hi)).ex.lo

noncomputable def Box.band (d : Box) (hd : d.ok = true) : Band := by
  simp only [ok,decide_eq_true_eq] at hd
  refine ⟨Q.val d.l.lo,Q.val d.l.hi,Q.val d.a.lo,Q.val d.a.hi,?_,?_,?_,?_⟩
  · rw [← Q.val_zero,Q.val_lt]; exact hd.1
  · exact (Q.val_le.mpr hd.2.1).trans_eq (by norm_num [Q.val,Q.scale])
  · rw [← Q.val_zero,Q.val_lt]; exact hd.2.2.1
  rw [← Q.val_scale,Q.val_lt]; exact hd.2.2.2

def Node.mark (d : Box) (n : Node) := min n.x d.z.lo

noncomputable def Node.cell (d : Box) (n : Node) : RaisedCheck.Cell :=
  ⟨Q.val n.x,Q.val n.y,Q.val (n.mark d),Q.val n.r,Q.val n.h⟩

noncomputable def Node.bracket (n : Node) : Band.Bracket :=
  ⟨Q.val n.ru,Q.val n.ru',Q.val n.hu,Q.val n.hu'⟩

end Sharp.Fixed.Cert
