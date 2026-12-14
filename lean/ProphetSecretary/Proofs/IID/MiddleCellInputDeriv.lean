module

public import ProphetSecretary.Proofs.IID.MiddleCellInput
public import ProphetSecretary.Proofs.IID.MiddleCellDeriv

/-! A rate strictly inside the certified box has a neighborhood of
compatible trajectories, even at the ends of the middle range. -/
@[expose] public section
open Real Set Filter
open scoped Topology
namespace Sharp.IID.Middle.Cell
open Expr Model Output

variable {l : ℝ} {L : Q}

private theorem nearby (hL : l ∈ Ioo (Q.val L.lo) (Q.val L.hi)) :
    ∀ᶠ s in 𝓝 l, L.Holds s :=
  Icc_mem_nhds hL.1 hL.2

theorem single_deriv {U X : Box 8} {V Y : Box 14}
    (h₁ : Segment (augment Fields.first) U ⟨0,init1 L⟩ ⟨Q.scale,X⟩)
    (h₂ : Segment (augment Fields.second) V ⟨0,next1 L X⟩ ⟨Q.scale,Y⟩)
    (hok : ok1 L U X V Y = true)
    (hl : l ∈ Icc 0.30 0.55) (hL : l ∈ Ioo (Q.val L.lo) (Q.val L.hi)) :
    Implements l (canonical l) ∧ HasDerivAt canonical (deriv canonical l) l ∧
    (read1 boxOps L Y).v.Holds (canonical l) ∧
    (read1 boxOps L Y).d.Holds (deriv canonical l) := by
  obtain ⟨x,y,h⟩ := single h₁ h₂ hok
  obtain ⟨hu,hv⟩ := single_ranges hok
  have hh : L.Holds l := (nearby hL).self_of_nhds
  refine ⟨(single_point h₁ h₂ hok hl hh).2, single_bound (x := x) (y := y) hu hv ?_ hh
    ((by norm_num : (0:ℝ) < 0.30).trans_le hl.1) (h l hh).2.2.2.2 ?_⟩
  · exact (nearby hL).mono fun s hs =>
      ⟨(h s hs).1,(h s hs).2.1,(h s hs).2.2.1⟩
  · simp only [ok1,pointOK,Bool.and_eq_true] at hok
    exact hok.2

theorem double_deriv {U X : Box 16} {V Y : Box 28}
    (h₁ : Segment (augment (augment Fields.first)) U ⟨0,init2 L⟩ ⟨Q.scale,X⟩)
    (h₂ : Segment (augment (augment Fields.second)) V ⟨0,next2 L X⟩ ⟨Q.scale,Y⟩)
    (hok : ok2 L U X V Y = true)
    (hl : l ∈ Icc 0.30 0.55) (hL : l ∈ Ioo (Q.val L.lo) (Q.val L.hi)) :
    Implements l (canonical l) ∧ HasDerivAt canonical (deriv canonical l) l ∧
    HasDerivAt (deriv canonical) (deriv (deriv canonical) l) l ∧
    Covers (read2 boxOps L Y) ⟨canonical l,deriv canonical l,deriv (deriv canonical) l⟩ := by
  obtain ⟨x,y,h⟩ := double h₁ h₂ hok
  obtain ⟨hu,hv⟩ := double_ranges hok
  have hh : L.Holds l := (nearby hL).self_of_nhds
  refine ⟨(double_point h₁ h₂ hok hl hh).2, double_bound (x := x) (y := y) hu hv ?_ hh
    ((by norm_num : (0:ℝ) < 0.30).trans_le hl.1) (h l hh).2.2.2.2 ?_⟩
  · exact (nearby hL).mono fun s hs =>
      ⟨(h s hs).1,(h s hs).2.1,(h s hs).2.2.1⟩
  · simp only [ok2,ok1,pointOK,Bool.and_eq_true] at hok
    exact hok.2

end Sharp.IID.Middle.Cell
