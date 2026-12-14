module

public import ProphetSecretary.Proofs.IID.MiddleCover
public import ProphetSecretary.Proofs.IID.MiddleCellInputDeriv

/-! Join the local solution on each pair of normalized arcs to the
midpoint and second derivative tests. The certified rate interval L is
slightly wider than the closed block, including at the splice rates. -/
@[expose] public section
open Real Set
namespace Sharp.IID.Middle.Cover
open Model Cell Expr Output

def inside (a b : ℤ) (L : Q) : Bool :=
  decide (300*tick ≤ a) && decide (b ≤ 550*tick) &&
  decide (L.lo < a) && decide (b < L.hi)

variable {a b m : ℤ} {L : Q}

theorem inside_spec (h : inside a b L = true) {x : ℝ} (hx : x ∈ Icc (Q.val a) (Q.val b)) :
    x ∈ Icc (0.30:ℝ) 0.55 ∧ x ∈ Ioo (Q.val L.lo) (Q.val L.hi) := by
  simp only [inside,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := h
  refine ⟨⟨?_,?_⟩,⟨(Q.val_lt.mpr h₃).trans_le hx.1,hx.2.trans_lt (Q.val_lt.mpr h₄)⟩⟩
  · exact (show (0.30:ℝ) = Q.val (300*tick) by norm_num [Q.val,Q.scale,tick]).trans_le
      ((Q.val_le.mpr h₁).trans hx.1)
  · exact (hx.2.trans (Q.val_le.mpr h₂)).trans_eq (by norm_num [Q.val,Q.scale,tick])

theorem at_point {U X : Box 4} {V Y : Box 7}
    (h₁ : Segment Fields.first U ⟨0,startFirst (Q.exact m)⟩ ⟨Q.scale,X⟩)
    (h₂ : Segment Fields.second V ⟨0,startSecond (Q.exact m) X⟩ ⟨Q.scale,Y⟩)
    (hok : pointOK (Q.exact m) U X V Y = true)
    (hm : decide (300*tick ≤ m ∧ m ≤ 550*tick) = true) :
    (Output.residual (Q.exact m) (Y 1) (Y 2) (Y 3)).Holds (canonical (Q.val m)) := by
  have hh := of_decide_eq_true hm
  have hl := (Q.val_le.mpr hh.1)
  have hu := (Q.val_le.mpr hh.2)
  rw [show Q.val (300*tick) = 0.30 by norm_num [Q.val,Q.scale,tick]] at hl
  rw [show Q.val (550*tick) = 0.55 by norm_num [Q.val,Q.scale,tick]] at hu
  exact (point_sound ⟨hl,hu⟩ (Q.exact_holds m) h₁ h₂ hok).1

theorem outer_cell {U X : Box 8} {V Y : Box 14} {q : Q}
    (h₁ : Segment (augment Fields.first) U ⟨0,init1 L⟩ ⟨Q.scale,X⟩)
    (h₂ : Segment (augment Fields.second) V ⟨0,next1 L X⟩ ⟨Q.scale,Y⟩)
    (hok : ok1 L U X V Y = true)
    (hm : q.Holds (canonical (Q.val m)))
    (check : (inside a b L && decide (a ≤ m ∧ m ≤ b) &&
      good b (shifted a b m q (read1 boxOps L Y).d)) = true) : Block outer a b := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨hi,hmid⟩,he⟩ := check
  have hp (t) (ht : t ∈ Icc (Q.val a) (Q.val b)) :=
    single_deriv h₁ h₂ hok (inside_spec hi ht).1 (inside_spec hi ht).2
  intro x hx
  refine ⟨(hp x hx).1,shift ⟨Q.val_le.mpr hmid.1,Q.val_le.mpr hmid.2⟩ hm ?_ he x hx⟩
  exact fun t ht => ⟨(hp t ht).2.1,(hp t ht).2.2.2⟩

theorem central_cell {U X : Box 16} {V Y : Box 28}
    (h₁ : Segment (augment (augment Fields.first)) U ⟨0,init2 L⟩ ⟨Q.scale,X⟩)
    (h₂ : Segment (augment (augment Fields.second)) V ⟨0,next2 L X⟩ ⟨Q.scale,Y⟩)
    (hok : ok2 L U X V Y = true)
    (check : (inside a b L && decide (799*10^35 ≤ (read2 boxOps L Y).dd.lo)) = true) :
    Block center a b := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at check
  intro x hx
  have hi := inside_spec check.1 hx
  obtain ⟨hs,hf,hg,hb⟩ := double_deriv h₁ h₂ hok hi.1 hi.2
  exact ⟨hs,hf,hg,(show (0.00799:ℝ) = Q.val (799*10^35) by
    norm_num [Q.val,Q.scale]).trans_le ((Q.val_le.mpr check.2).trans hb.2.2.1)⟩

end Sharp.IID.Middle.Cover
