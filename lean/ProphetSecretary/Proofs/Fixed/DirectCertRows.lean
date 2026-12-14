module

public import ProphetSecretary.Proofs.Fixed.DirectCertScore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
open Real Set
namespace Sharp.Fixed.Cert.Direct
open IID.Middle DirectCheck


variable {d : Box} {g : Grid} {b : Bin} {l a G k : ℝ} {t : Tangent}

/-- The duration and moment tests do not depend on the rate bin. -/
def entriesOK (d : Box) (g : Grid) : Bool :=
  (List.range g.n).all fun i => entryOK d (g.get i)

def rowOK (d : Box) (g : Grid) (b : Bin) (f : ℤ → ℤ) : Bool :=
  (List.range g.n).all fun i => accept d b f (g.get i)

theorem row_sound {f : ℤ → ℤ} (hd : d.ok = true) (hg : g.ok = true)
    (he : entriesOK d g = true) (hb : b.ok d = true)
    (hl : d.l.Holds l) (ha : d.a.Holds a) (hk' : b.k.Holds k) (hk : k ∈ Ioc 0 l)
    (hH : cap l a 0 ≤ Q.val d.H.hi) (ht : t.valid l a k)
    (hm : Monotone (t.line l a (cap l a 0) G k false))
    (hf : ∀ x : ℤ, 0 ≤ x → Q.val (f x) ≤ t.line l a (cap l a 0) G k false (Q.val x))
    (hc : rowOK d g b f = true) : Row l a G k (g.cells hg) := by
  refine ⟨t,fun i => Q.val (score d b (g.get i).node).hi,ht,hm,?_⟩
  intro i hi
  change i < g.n at hi
  have hx : (g.cells hg).edge i = Q.val (g.get i).node.x :=
    congrArg Q.val (ite_eq_right hi.ne)
  have hy : (g.cells hg).edge (i+1) = Q.val (g.get i).node.y :=
    congrArg Q.val (g.bounds hg hi).1.symm
  have h₀ := ((g.cells hg).edge_mem hi.le).1.trans_eq hx
  constructor
  · intro x hw
    rw [Cells.band,hx,hy] at hw
    exact loss_bound hd hb hl ha hk' hk hH
      (List.all_eq_true.mp he i (List.mem_range.mpr hi)) hw
  rw [hx]
  exact accept_sound hb hk' hk h₀ hf (List.all_eq_true.mp hc i (List.mem_range.mpr hi))

/-- The parameter interpolation penalty is rounded upward once per box.
All four corners must beat its sum with the strict target margin. -/
def penaltyBox (d : Box) :=
  let dl := Q.exact (d.l.hi-d.l.lo)
  let da := Q.exact (d.a.hi-d.a.lo)
  (((Q.nat 5).mul (dl.mul dl)).add ((Q.nat 7).mul (da.mul da))).byNat 8

def marginOK (d : Box) (q : ℤ) := decide (margin + (penaltyBox d).hi < q)

theorem margin_sound {q : ℤ} (h : marginOK d q = true) :
    0.000001 < Q.val q - penalty (Q.val d.l.lo) (Q.val d.l.hi) (Q.val d.a.lo) (Q.val d.a.hi) := by
  have dl := Q.exact_holds (d.l.hi-d.l.lo)
  have da := Q.exact_holds (d.a.hi-d.a.lo)
  have hh : (penaltyBox d).Holds
      (penalty (Q.val d.l.lo) (Q.val d.l.hi) (Q.val d.a.lo) (Q.val d.a.hi)) := by
    simpa only [penaltyBox,penalty,val_sub,sq,Nat.cast_ofNat] using
      (((Q.nat_holds 5).mul (dl.mul dl)).add ((Q.nat_holds 7).mul (da.mul da))).byNat 8 (by decide)
  have he := Q.val_lt.mpr (of_decide_eq_true h)
  rw [Q.val_add,margin_val] at he
  exact lt_sub_iff_add_lt.mpr ((add_le_add le_rfl hh.2).trans_lt he)

end Sharp.Fixed.Cert.Direct
