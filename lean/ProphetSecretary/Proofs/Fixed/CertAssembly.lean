module

public import ProphetSecretary.Proofs.Fixed.Cert
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section
open Real Set
namespace Sharp.Fixed.Cert
open IID.Middle DirectCheck

/-! Composition of separately checked leaves. The proofs below never
re-evaluate the checker at an interior node. The four endpoint integers
of each subrectangle are arguments so that the generated proofs can
name each child independently. -/

variable {t u : Tree} {d : Leaf} {L A : Q} {m : ℤ}

theorem exact_leaf (h : d.check = true) :
    (Tree.leaf d).check d.d.l d.d.a = true := by
  simp [Tree.check,Q.subset,h]

theorem padded_leaf (hL : L.subset d.d.l = true) (hA : A.subset d.d.a = true)
    (h : d.check = true) : (Tree.leaf d).check L A = true := by
  simp only [Tree.check,hL,hA,h,Bool.and_self]

theorem join_rate (hl : t.check ⟨L.lo,m⟩ A = true)
    (hr : u.check ⟨m,L.hi⟩ A = true) :
    (Tree.rate m t u).check L A = true := by
  rw [Tree.check,hl,hr]; rfl

theorem join_cutoff (hl : t.check L ⟨A.lo,m⟩ = true)
    (hr : u.check L ⟨m,A.hi⟩ = true) :
    (Tree.cutoff m t u).check L A = true := by
  rw [Tree.check,hl,hr]; rfl

def NumericalLeaves : Prop := ∃ t : Tree, check t = true

theorem central_comparison (h : NumericalLeaves) : Central.Comparison := by
  obtain ⟨t,ht⟩ := h
  exact sound ht

end Sharp.Fixed.Cert
