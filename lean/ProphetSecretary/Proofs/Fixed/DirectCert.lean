module

public import ProphetSecretary.Proofs.Fixed.DirectCertRows
public import ProphetSecretary.Proofs.Fixed.DirectCertTangent
public import ProphetSecretary.Proofs.Fixed.DirectCertCover
public import ProphetSecretary.Proofs.Fixed.DirectCertCorner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
open Real Set
namespace Sharp.Fixed.Cert.Direct
open IID.Middle DirectCheck


/-! Verifier for the direct integral in fix-num.tex 428–476.
A leaf contains one loss grid for all four corners, the time and rank
subdivisions, a common lower bound at the corners, and the rate bins.
No choice made by the search for these witnesses enters the proof. -/

structure Leaf where
  d : Box
  grid : Grid
  bins : List Bin
  witness : Witness
  q : ℤ

def cornersOK (d : Box) (g : Grid) (q : ℤ) (w : Witness) :=
  corner g d.l.lo d.a.lo q w && corner g d.l.hi d.a.hi q w &&
  corner g d.l.lo d.a.hi q w && corner g d.l.hi d.a.lo q w &&
  marginOK d q

theorem corners_sound {d : Box} {g : Grid} {q : ℤ} {w : Witness}
    (hd : d.ok = true) (hg : g.ok = true) (h : cornersOK d g q w = true) :
    (d.band hd).Corners (g.cells hg) (Q.val q) := by
  simp only [cornersOK,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,hm⟩ := h
  refine ⟨?_,margin_sound hm⟩
  intro l hl a ha
  simp only [mem_insert_iff,mem_singleton_iff] at hl ha
  rcases hl with rfl|rfl <;> rcases ha with rfl|rfl
  · exact corner_sound hg h₁
  · exact corner_sound hg h₃
  · exact corner_sound hg h₄
  · exact corner_sound hg h₂

def Leaf.check (u : Leaf) : Bool :=
  u.d.ok && u.grid.ok && entriesOK u.d u.grid && cover u.d.l.hi 0 u.bins &&
  u.bins.all (fun b => b.ok u.d && tangentOK u.d b &&
    rowOK u.d u.grid b (line u.d b)) &&
  cornersOK u.d u.grid u.q u.witness

theorem leaf_sound (u : Leaf) (h : u.check = true) : Covers u.d.l u.d.a := by
  intro l a G hl ha hG
  simp only [Leaf.check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hd,hg⟩,he⟩,hc⟩,ht⟩,hw⟩ := h
  refine Band.certify (u.d.band hd) hl ha (corners_sound hd hg hw) ?_
  intro k hk
  obtain ⟨b,hm,hk'⟩ := cover_sound hc (Q.val_zero.trans_lt hk.1) (hk.2.trans hl.2)
  have hh := List.all_eq_true.mp ht b hm
  simp only [Bool.and_eq_true] at hh
  obtain ⟨t,hv,hm',hf⟩ := tangent hd hh.1.2 hl ha hk' hG hk
  have hcap := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hh.1.2).1).1
  exact row_sound hd hg he hh.1.1 hl ha hk' hk
    (directCap_sound hd hcap hl ha hG) hv hm' hf hh.2

def verify (t : Certificate Leaf) : Bool := check Leaf.check Leaf.d t

theorem verify_sound {t : Certificate Leaf} (h : verify t = true) : Discrete.DirectCheck :=
  sound (leafCheck:=Leaf.check) (box:=Leaf.d) leaf_sound h

theorem of_witness (h : ∃ t, verify t = true) : Discrete.DirectCheck := by
  obtain ⟨_,ht⟩ := h
  exact verify_sound ht

end Sharp.Fixed.Cert.Direct
