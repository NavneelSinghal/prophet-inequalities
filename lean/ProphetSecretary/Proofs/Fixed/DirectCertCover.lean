module

public import ProphetSecretary.Proofs.Fixed.CertData
public import ProphetSecretary.Proofs.Fixed.DirectStatement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Cover the direct range by the two cutoff intervals at small rates and
the full cutoff interval at large rates. Each tree can subdivide either
coordinate, and its leaf checks may certify larger rectangles. -/

@[expose] public section
open Real Set
namespace Sharp.Fixed.Cert.Direct
open IID.Middle DirectCheck

def Covers (L A : Q) : Prop :=
  ∀ (l a G : ℝ), L.Holds l → A.Holds a → G ∈ Icc 1 (1+l*cap l a 0) →
    ∃ D : Fn, Windows.steps D ∧ (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ D x) ∧
      (∀ k ∈ Ioc 0 l, ∃ t, debit l a G k D t) ∧ 0.000001 < direct l a D

inductive Tree (Leaf : Type) where
  | leaf (u : Leaf)
  | rate (m : ℤ) (left right : Tree Leaf)
  | cutoff (m : ℤ) (left right : Tree Leaf)

structure Certificate (Leaf : Type) where
  low : Tree Leaf
  high : Tree Leaf
  upper : Tree Leaf

variable {Leaf : Type} {leafCheck : Leaf → Bool} {box : Leaf → Box}

def Tree.check (leafCheck : Leaf → Bool) (box : Leaf → Box) : Tree Leaf → Q → Q → Bool
  | .leaf u, l, a => l.subset (box u).l && a.subset (box u).a && leafCheck u
  | .rate m t₁ t₂, l, a =>
    t₁.check leafCheck box ⟨l.lo,m⟩ a && t₂.check leafCheck box ⟨m,l.hi⟩ a
  | .cutoff m t₁ t₂, l, a =>
    t₁.check leafCheck box l ⟨a.lo,m⟩ && t₂.check leafCheck box l ⟨m,a.hi⟩

theorem tree_sound (hleaf : ∀ u, leafCheck u = true → Covers (box u).l (box u).a)
    {t : Tree Leaf} {L A : Q} (h : t.check leafCheck box L A = true) : Covers L A := by
  induction t generalizing L A with
  | leaf u =>
    simp only [Tree.check,Bool.and_eq_true] at h
    intro l a G hl ha
    exact hleaf u h.2 l a G (hl.subset h.1.1) (ha.subset h.1.2)
  | rate m left right ih₁ ih₂ =>
    simp only [Tree.check,Bool.and_eq_true] at h
    intro l a G hl ha
    rcases le_total l (Q.val m) with h'|h'
    · exact ih₁ h.1 l a G ⟨hl.1,h'⟩ ha
    exact ih₂ h.2 l a G ⟨h',hl.2⟩ ha
  | cutoff m left right ih₁ ih₂ =>
    simp only [Tree.check,Bool.and_eq_true] at h
    intro l a G hl ha
    rcases le_total a (Q.val m) with h'|h'
    · exact ih₁ h.1 l a G hl ⟨ha.1,h'⟩
    exact ih₂ h.2 l a G hl ⟨h',ha.2⟩

def smallRates : Q := ⟨4*10^38,455*10^37⟩
def largeRates : Q := ⟨455*10^37,65*10^38⟩
def lowCutoffs : Q := ⟨10^39,565*10^37⟩
def highCutoffs : Q := ⟨64*10^38,9*10^39⟩
def allCutoffs : Q := ⟨10^39,9*10^39⟩

def check (leafCheck : Leaf → Bool) (box : Leaf → Box) (t : Certificate Leaf) : Bool :=
  t.low.check leafCheck box smallRates lowCutoffs &&
  t.high.check leafCheck box smallRates highCutoffs &&
  t.upper.check leafCheck box largeRates allCutoffs

theorem sound (hleaf : ∀ u, leafCheck u = true → Covers (box u).l (box u).a)
    {t : Certificate Leaf} (h : check leafCheck box t = true) : Discrete.DirectCheck := by
  simp only [check,Bool.and_eq_true] at h
  intro l a G hr
  rcases hr with ⟨hl,ha⟩|⟨hl,ha⟩
  · have hl' : smallRates.Holds l := by
      norm_num [smallRates,Q.Holds,Q.val,Q.scale]
      constructor <;> linarith only [hl.1,hl.2]
    rcases ha with ha|ha
    · refine tree_sound hleaf h.1.1 l a G hl' ?_
      norm_num [lowCutoffs,Q.Holds,Q.val,Q.scale]
      constructor <;> linarith only [ha.1,ha.2]
    refine tree_sound hleaf h.1.2 l a G hl' ?_
    norm_num [highCutoffs,Q.Holds,Q.val,Q.scale]
    constructor <;> linarith only [ha.1,ha.2]
  refine tree_sound hleaf h.2 l a G ?_ ?_
  · norm_num [largeRates,Q.Holds,Q.val,Q.scale]
    constructor <;> linarith only [hl.1,hl.2]
  norm_num [allCutoffs,Q.Holds,Q.val,Q.scale]
  constructor <;> linarith only [ha.1,ha.2]

end Sharp.Fixed.Cert.Direct
