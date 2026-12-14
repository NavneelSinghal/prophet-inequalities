module

public import ProphetSecretary.Proofs.Fixed.CertNodes
public import ProphetSecretary.Proofs.Fixed.CertTangent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section
open Real Set
namespace Sharp.Fixed.Cert
open IID.Middle DirectCheck

/-! Boolean checker for the central comparison of fix-num.tex.
A leaf contains a root bracket, one list of mark cells and one tangent
witness per rate bin. The tree splits the two outer parameter intervals.
Leaves may use padded intervals so long as they contain their assigned
rectangle. No search heuristic is part of the proof. -/

def Leaf.check (u : Leaf) : Bool :=
  let d := u.d
  let cs := u.nodes.map (prepare d)
  u.ready && u.bins.all (fun b =>
    b.ok d && tangentOK d b && passes d b (line d b) cs)

def Covers (L A : Q) : Prop :=
  ∀ (l a z G : ℝ), L.Holds l → A.Holds a →
    centralRange l a → reference l a z → scale l a z G →
    ∀ k ∈ Ioc 0 l, ∃ t : Tangent, t.valid l a k ∧
      Monotone (t.line l a (cap l a z) G k true) ∧
      ∃ B, RaisedCheck.Sweep l a z G k t 0 B

theorem leaf_sound {u : Leaf} (h : u.check = true) : Covers u.d.l u.d.a := by
  intro l a z G hl ha hr hz hs k hk
  simp only [Leaf.check,Bool.and_eq_true] at h
  obtain ⟨hd,hz',hq,hc,b,hm,hk'⟩ := ready_sound h.1 hl ha hr hz hk
  have hb := List.all_eq_true.mp h.2 b hm
  simp only [Bool.and_eq_true] at hb
  obtain ⟨t,hv,ht,hf⟩ := tangent hd hb.1.2 hl ha hz' hk' hr hz hs hk
  obtain ⟨B,hB⟩ := passes_sound hb.1.1 hl hk' hf hc hb.2
  exact ⟨t,hv,ht,B,CheckMoment.sweep (d:=u.d.band hd) (w:=Q.val u.d.z.lo) (q:=Q.val u.d.q) (p:=Q.val b.p) hl ha hz hk hz'.1 hq
    (Bin.p_upper hb.1.1 hk') hB⟩

inductive Tree where
  | leaf (u : Leaf)
  | rate (m : ℤ) (left right : Tree)
  | cutoff (m : ℤ) (left right : Tree)

def Tree.check : Tree → Q → Q → Bool
  | .leaf u, l, a => l.subset u.d.l && a.subset u.d.a && u.check
  | .rate m t₁ t₂, l, a =>
    t₁.check ⟨l.lo,m⟩ a && t₂.check ⟨m,l.hi⟩ a
  | .cutoff m t₁ t₂, l, a =>
    t₁.check l ⟨a.lo,m⟩ && t₂.check l ⟨m,a.hi⟩

theorem tree_sound {t : Tree} {L A : Q} (h : t.check L A = true) : Covers L A := by
  induction t generalizing L A with
  | leaf u =>
    simp only [Tree.check,Bool.and_eq_true] at h
    intro l a z G hl ha
    exact leaf_sound h.2 l a z G (hl.subset h.1.1) (ha.subset h.1.2)
  | rate m left right ih₁ ih₂ =>
    simp only [Tree.check,Bool.and_eq_true] at h
    intro l a z G hl ha
    rcases le_total l (Q.val m) with h'|h'
    · exact ih₁ h.1 l a z G ⟨hl.1,h'⟩ ha
    exact ih₂ h.2 l a z G ⟨h',hl.2⟩ ha
  | cutoff m left right ih₁ ih₂ =>
    simp only [Tree.check,Bool.and_eq_true] at h
    intro l a z G hl ha
    rcases le_total a (Q.val m) with h'|h'
    · exact ih₁ h.1 l a z G hl ⟨ha.1,h'⟩
    exact ih₂ h.2 l a z G hl ⟨h',ha.2⟩

def rates : Q := ⟨4*10^38,455*10^37⟩
def cutoffs : Q := ⟨5*10^39,64*10^38⟩

def check (t : Tree) := t.check rates cutoffs

theorem checks {t : Tree} (h : check t = true) : RaisedCheck.Checks := by
  intro l a z G hr hz hs k hk
  have hl : rates.Holds l := by
    norm_num [rates,Q.Holds,Q.val,Q.scale]
    constructor <;> linarith only [hr.1.1,hr.1.2]
  have ha : cutoffs.Holds a := by
    norm_num [cutoffs,Q.Holds,Q.val,Q.scale]
    constructor <;> linarith only [hr.2.1,hr.2.2]
  exact tree_sound h l a z G hl ha hr hz hs k hk

theorem sound {t : Tree} (h : check t = true) : Central.Comparison :=
  RaisedCheck.reduction (checks h)

end Sharp.Fixed.Cert
