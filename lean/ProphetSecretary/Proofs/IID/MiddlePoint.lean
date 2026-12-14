module

public import ProphetSecretary.Proofs.IID.MiddleCanonical
public import ProphetSecretary.Proofs.IID.MiddleChain
import Mathlib.Tactic.FinCases

/-! Terminal checks for a pair of certified normalized arcs. Both start
and end times are independent of the rate, which is the first coordinate
of each normalized state. -/
@[expose] public section
open Real Set
namespace Sharp.IID.Middle.Model

def startFirst (L : Q) : Box 4 :=
  ![L,Q.exact 0,Output.one,Q.exact 0]

def startSecond (L : Q) (X : Box 4) : Box 7 :=
  ![L,X 1,X 2,X 3,Q.exact 0,Output.one,Q.exact 0]

def firstOK (U : Box 4) : Bool :=
  decide ((U 1).hi < Q.scale) && (U 2).positive

def secondOK (V : Box 7) : Bool :=
  decide ((V 1).hi < Q.scale) && (V 2).positive && decide ((V 6).hi ≤ Q.scale/2)

def pointOK (L : Q) (U X : Box 4) (V Y : Box 7) : Bool :=
  firstOK U && secondOK V && decide (Fields.τInt < (X 1).lo) && Output.ok L (Y 1) (Y 2)

variable {l : ℝ} {L : Q} {U X : Box 4} {V Y : Box 7}

theorem mem_startFirst (hL : L.Holds l) : Mem (startFirst L) ![l,0,1,0] := by
  have hz : (Q.exact 0).Holds 0 := by simpa using Q.exact_holds 0
  intro i
  fin_cases i
  · exact hL
  · exact hz
  · exact Output.one_holds
  · exact hz

theorem mem_startSecond (hL : L.Holds l) {x : Vec 4} (hx : Mem X x) :
    Mem (startSecond L X) ![l,x 1,x 2,x 3,0,1,0] := by
  have hz : (Q.exact 0).Holds 0 := by simpa using Q.exact_holds 0
  intro i
  fin_cases i
  · exact hL
  · exact hx 1
  · exact hx 2
  · exact hx 3
  · exact hz
  · exact Output.one_holds
  · exact hz

theorem first_range (h : firstOK U = true) {x : Vec 4} (hx : Mem U x) :
    x 1 < 1 ∧ 0 < x 2 := by
  simp only [firstOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨(hx 1).2.trans_lt ((Q.val_lt.mpr h.1).trans_eq Q.val_scale), (hx 2).pos h.2⟩

theorem second_range (h : secondOK V = true) {y : Vec 7} (hy : Mem V y) :
    y 1 < 1 ∧ 0 < y 2 ∧ y 6 ≤ 0.5 := by
  simp only [secondOK, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨(hy 1).2.trans_lt ((Q.val_lt.mpr h.1.1).trans_eq Q.val_scale),
    (hy 2).pos h.1.2, (hy 6).2.trans ((Q.val_le.mpr h.2).trans ?_)⟩
  have he := Q.val_ediv_le (a := Q.scale) (by decide : (0:ℤ) < 2)
  norm_num at he
  exact he.trans (by norm_num)

theorem point_first_range (hok : pointOK L U X V Y = true) {x : Vec 4} (hx : Mem U x) :
    x 1 < 1 ∧ 0 < x 2 := by
  simp only [pointOK, Bool.and_eq_true] at hok
  exact first_range hok.1.1.1 hx

theorem point_second_range (hok : pointOK L U X V Y = true) {y : Vec 7} (hy : Mem V y) :
    y 1 < 1 ∧ 0 < y 2 ∧ y 6 ≤ 0.5 := by
  simp only [pointOK, Bool.and_eq_true] at hok
  exact second_range hok.1.1.2 hy

theorem segment_unit {n : ℕ} {F : Field n} {W A B : Box n} {y : Vec n}
    (h : Segment F W ⟨0,A⟩ ⟨Q.scale,B⟩) (hy : Mem A y) :
    ∃ x : ℝ → Vec n, x 0 = y ∧ Fields.Solves F x ∧
      (∀ t ∈ Icc (0:ℝ) 1, Mem W (x t)) ∧ Mem B (x 1) := by
  have hh := h.2 y hy
  simp only [Q.val_zero,Q.val_scale] at hh
  exact hh

theorem point_sound (hl : l ∈ Icc 0.30 0.55) (hL : L.Holds l)
    (h₁ : Segment Fields.first U ⟨0,startFirst L⟩ ⟨Q.scale,X⟩)
    (h₂ : Segment Fields.second V ⟨0,startSecond L X⟩ ⟨Q.scale,Y⟩)
    (hok : pointOK L U X V Y = true) :
    (Output.residual L (Y 1) (Y 2) (Y 3)).Holds (canonical l) ∧ Implements l (canonical l) := by
  obtain ⟨x,hi,hx,hu,hX⟩ := segment_unit h₁ (mem_startFirst hL)
  obtain ⟨y,hj,hy,hv,hY⟩ := segment_unit h₂ (mem_startSecond hL hX)
  have hr t ht := point_first_range hok (hu t ht)
  have hs t ht := point_second_range hok (hv t ht)
  have hp : PairSol l x y := ⟨hx,hy,hi,hj,hr,hs⟩
  rw [hp.eq]
  simp only [pointOK,Bool.and_eq_true,decide_eq_true_eq] at hok
  have hsep : τ < x 1 1 := Fields.τInt_val.symm.trans_lt
    ((Q.val_lt.mpr hok.1.2).trans_le (hX 1).1)
  obtain ⟨hχ,hout⟩ := Output.holds hL (hY 1) (hY 2) (hY 3) hok.2
  exact ⟨hout,Fields.implements hl hx hy hi hj hr hs hsep hχ⟩

end Sharp.IID.Middle.Model
