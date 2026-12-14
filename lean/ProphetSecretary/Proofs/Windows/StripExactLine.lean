module

public import ProphetSecretary.Proofs.Windows.StripExactData

/-! Rational checks for the 25 midpoint samples in the initial polygons.
The slope may be rounded down and the subtracted constant rounded up. -/

@[expose] public section
open Real Set
namespace Sharp.Windows.Strip.Exact.Node

def lineOK (n : Node) (u a d : ℚ) : Bool :=
  decide (∀ j ∈ Finset.range 25, 0 < 1-u*n.e j) &&
  decide (0 ≤ a) &&
  decide (a ≤ n.y * (∑ j ∈ Finset.range 25, 1/(1-u*n.e j)^2) / 25) &&
  decide (n.y * (∑ j ∈ Finset.range 25, n.e j*u^2/(1-u*n.e j)^2) / 25 ≤ d)

def meanOK (n : Node) : Bool :=
  decide (n.M ≤ (∑ j ∈ Finset.range 25, n.e j) / 25)

variable {n : Node} {g : ℝ} {U Uc : Fn}

theorem line_sound {u a d : ℚ} (hs : n.Samples g U Uc) (h : n.lineOK u a d = true) :
    Potential.Line n.y (Profile.gap g n.y U Uc) a d := by
  simp only [lineOK, Bool.and_eq_true, decide_eq_true_eq, Finset.mem_range] at h
  obtain ⟨⟨⟨hden,h0⟩,ha⟩,hd⟩ := h
  refine Strip.Samples.line hs (u := (u : ℝ)) ?_ ⟨?_,?_⟩ ?_
  · intro j hj
    exact_mod_cast hden j hj
  · exact_mod_cast h0
  · exact_mod_cast ha
  · exact_mod_cast hd

theorem mean_sound (hs : n.Samples g U Uc) (h : n.meanOK = true) :
    (n.y:ℝ) * n.M ≤ ∫ t in (0:ℝ)..n.y, Profile.gap g n.y U Uc t := by
  simp only [meanOK, decide_eq_true_eq] at h
  apply Strip.Samples.mean hs
  exact_mod_cast h

end Sharp.Windows.Strip.Exact.Node
