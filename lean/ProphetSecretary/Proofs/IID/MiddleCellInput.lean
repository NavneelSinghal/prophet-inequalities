module

public import ProphetSecretary.Proofs.IID.MiddleCellInputBoxes
import Mathlib.Tactic.Choose

/-! A pair of verified segments supplies normalized solutions for
every rate in the closed interval. Projecting the augmented systems gives
the policy and terminal surplus at any rate in the middle range. -/
@[expose] public section
open Real Set
namespace Sharp.IID.Middle.Cell
open Expr Model

variable {l : ℝ} {L : Q}

private theorem of_terminal {x : ℝ → Vec 4} {y : ℝ → Vec 7}
    {U X : Box 4} {V Y : Box 7} (hl : l ∈ Icc 0.30 0.55) (hL : L.Holds l)
    (hok : pointOK L U X V Y = true) (h : PairSol l x y)
    (hx : Mem X (x 1)) (hy : Mem Y (y 1)) :
    (Output.residual L (Y 1) (Y 2) (Y 3)).Holds (canonical l) ∧ Implements l (canonical l) := by
  rw [h.eq]
  simp only [pointOK,Bool.and_eq_true,decide_eq_true_eq] at hok
  have sep : τ < x 1 1 := Fields.τInt_val.symm.trans_lt ((Q.val_lt.mpr hok.1.2).trans_le (hx 1).1)
  obtain ⟨hu,hh⟩ := Output.holds hL (hy 1) (hy 2) (hy 3) hok.2
  exact ⟨hh,Fields.implements hl h.first h.second h.start h.join h.first_range h.second_range sep hu⟩

section Single

variable {U X : Box 8} {V Y : Box 14}

private theorem pair1 (hok : ok1 L U X V Y = true)
    {x : ℝ → Vec 8} {y : ℝ → Vec 14}
    (hi : x 0 = start1 l) (hj : y 0 = join1 l (x 1))
    (hx : Fields.Solves (augment Fields.first) x) (hy : Fields.Solves (augment Fields.second) y)
    (hu : ∀ t ∈ Icc (0:ℝ) 1, Mem U (x t)) (hv : ∀ t ∈ Icc (0:ℝ) 1, Mem V (y t)) :
    SinglePair l x y := by
  unfold ok1 at hok
  refine ⟨hx,hy,hi,hj,project hx,project hy,?_,?_,?_,?_⟩
  · rw [hi,start1,primal_append]
    rfl
  · rw [hj,join1,primal_append]
    rfl
  · exact fun t ht => point_first_range hok (mem_primal (n := 4) (hu t ht))
  · exact fun t ht => point_second_range hok (mem_primal (n := 7) (hv t ht))

variable (h₁ : Segment (augment Fields.first) U ⟨0,init1 L⟩ ⟨Q.scale,X⟩)
  (h₂ : Segment (augment Fields.second) V ⟨0,next1 L X⟩ ⟨Q.scale,Y⟩)
  (hok : ok1 L U X V Y = true)
include h₁ h₂ hok

theorem single :
    ∃ (x : ℝ → ℝ → Vec 8) (y : ℝ → ℝ → Vec 14), ∀ l, L.Holds l →
      SinglePair l (x l) (y l) ∧
      (∀ t ∈ Icc (0:ℝ) 1, Mem U (x l t)) ∧ (∀ t ∈ Icc (0:ℝ) 1, Mem V (y l t)) ∧
      Mem X (x l 1) ∧ Mem Y (y l 1) := by
  choose! x hi hx hu he using fun l (hL : L.Holds l) => segment_unit h₁ (init1_mem hL)
  choose! y hj hy hv hf using fun l (hL : L.Holds l) => segment_unit h₂ (next1_mem hL (he l hL))
  exact ⟨x,y,fun l hl => ⟨pair1 hok (hi l hl) (hj l hl) (hx l hl) (hy l hl) (hu l hl) (hv l hl),
    hu l hl,hv l hl,he l hl,hf l hl⟩⟩

theorem single_point (hl : l ∈ Icc 0.30 0.55) (hL : L.Holds l) :
    (Output.residual L (Y 1) (Y 2) (Y 3)).Holds (canonical l) ∧ Implements l (canonical l) := by
  obtain ⟨x,y,h⟩ := single h₁ h₂ hok
  obtain ⟨hp,_,_,hx,hy⟩ := h l hL
  unfold ok1 at hok
  have ht := of_terminal hl hL hok hp.pair (mem_primal (n := 4) hx) (mem_primal (n := 7) hy)

  rw [show primal (n:=7) Y 1 = Y 1 from rfl,show primal (n:=7) Y 2 = Y 2 from rfl,
    show primal (n:=7) Y 3 = Y 3 from rfl] at ht
  exact ht

end Single

section Double

variable {U X : Box 16} {V Y : Box 28}

private theorem pair2 (hok : ok2 L U X V Y = true)
    {x : ℝ → Vec 16} {y : ℝ → Vec 28}
    (hi : x 0 = start2 l) (hj : y 0 = join2 l (x 1))
    (hx : Fields.Solves (augment (augment Fields.first)) x)
    (hy : Fields.Solves (augment (augment Fields.second)) y)
    (hu : ∀ t ∈ Icc (0:ℝ) 1, Mem U (x t)) (hv : ∀ t ∈ Icc (0:ℝ) 1, Mem V (y t)) :
    DoublePair l x y := by
  unfold ok2 at hok
  refine ⟨hx,hy,hi,hj,(pair1 hok ?_ ?_ (project hx) (project hy)
    (fun t ht => mem_primal (n := 8) (hu t ht))
    (fun t ht => mem_primal (n := 14) (hv t ht))).pair⟩
  · rw [hi,start2,primal_append]
  · rw [hj,join2,primal_append]

variable (h₁ : Segment (augment (augment Fields.first)) U ⟨0,init2 L⟩ ⟨Q.scale,X⟩)
  (h₂ : Segment (augment (augment Fields.second)) V ⟨0,next2 L X⟩ ⟨Q.scale,Y⟩)
  (hok : ok2 L U X V Y = true)
include h₁ h₂ hok

theorem double :
    ∃ (x : ℝ → ℝ → Vec 16) (y : ℝ → ℝ → Vec 28), ∀ l, L.Holds l →
      DoublePair l (x l) (y l) ∧
      (∀ t ∈ Icc (0:ℝ) 1, Mem U (x l t)) ∧ (∀ t ∈ Icc (0:ℝ) 1, Mem V (y l t)) ∧
      Mem X (x l 1) ∧ Mem Y (y l 1) := by
  choose! x hi hx hu he using fun l (hL : L.Holds l) => segment_unit h₁ (init2_mem hL)
  choose! y hj hy hv hf using fun l (hL : L.Holds l) => segment_unit h₂ (next2_mem hL (he l hL))
  exact ⟨x,y,fun l hl => ⟨pair2 hok (hi l hl) (hj l hl) (hx l hl) (hy l hl) (hu l hl) (hv l hl),
    hu l hl,hv l hl,he l hl,hf l hl⟩⟩

theorem double_point (hl : l ∈ Icc 0.30 0.55) (hL : L.Holds l) :
    (Output.residual L (Y 1) (Y 2) (Y 3)).Holds (canonical l) ∧ Implements l (canonical l) := by
  obtain ⟨x,y,h⟩ := double h₁ h₂ hok
  obtain ⟨hp,_,_,hx,hy⟩ := h l hL
  unfold ok2 ok1 at hok
  have ht := of_terminal hl hL hok hp.pair
    (mem_primal (n := 4) (mem_primal (n := 8) hx))
    (mem_primal (n := 7) (mem_primal (n := 14) hy))

  rw [show primal (n:=7) (primal (n:=14) Y) 1 = Y 1 from rfl,
    show primal (n:=7) (primal (n:=14) Y) 2 = Y 2 from rfl,
    show primal (n:=7) (primal (n:=14) Y) 3 = Y 3 from rfl] at ht
  exact ht

end Double

end Sharp.IID.Middle.Cell
