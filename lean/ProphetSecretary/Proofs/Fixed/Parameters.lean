module

public import ProphetSecretary.Proofs.Fixed.Boundary
import Mathlib.Tactic.Linarith

/-! The auxiliary inequality at cutoff 0.5 in fix-num.tex:202–204.
The four columns in each check are the rate endpoints, the pending
duration and a lower bound for the spent duration. Each row verifies
the full interval by the monotonicity arguments of Boundary.lean.
These checks concern only the reference parameters, so they do not
certify the separate tangent estimates of fix-num.tex:239–284. -/

open Real Set Sharp.Fixed.Cutoff
namespace Sharp.Fixed.Param

private theorem cell0 : bounds 0.04 0.14375 0.821 0.863 := by
  norm_num [bounds, cost, qH, cLo, cHi, meanLen, halfSq, upper, lower,
    Finset.sum_range_succ, Nat.factorial]

private theorem cell1 : bounds 0.14375 0.195625 0.759 0.8771 := by
  norm_num [bounds, cost, qH, cLo, cHi, meanLen, halfSq, upper, lower,
    Finset.sum_range_succ, Nat.factorial]

private theorem cell2 : bounds 0.195625 0.2475 0.729 0.8602 := by
  norm_num [bounds, cost, qH, cLo, cHi, meanLen, halfSq, upper, lower,
    Finset.sum_range_succ, Nat.factorial]

private theorem cell3 : bounds 0.2475 0.299375 0.7 0.8417 := by
  norm_num [bounds, cost, qH, cLo, cHi, meanLen, halfSq, upper, lower,
    Finset.sum_range_succ, Nat.factorial]

private theorem cell4 : bounds 0.299375 0.3253125 0.667 0.8311 := by
  norm_num [bounds, cost, qH, cLo, cHi, meanLen, halfSq, upper, lower,
    Finset.sum_range_succ, Nat.factorial]

private theorem cell5 : bounds 0.3253125 0.35125 0.652 0.8203 := by
  norm_num [bounds, cost, qH, cLo, cHi, meanLen, halfSq, upper, lower,
    Finset.sum_range_succ, Nat.factorial]

private theorem cell6 : bounds 0.35125 0.3771875 0.637 0.8094 := by
  norm_num [bounds, cost, qH, cLo, cHi, meanLen, halfSq, upper, lower,
    Finset.sum_range_succ, Nat.factorial]

private theorem cell7 : bounds 0.3771875 0.39015625 0.621 0.8039 := by
  norm_num [bounds, cost, qH, cLo, cHi, meanLen, halfSq, upper, lower,
    Finset.sum_range_succ, Nat.factorial]

private theorem cell8 : bounds 0.39015625 0.403125 0.614 0.7988 := by
  norm_num [bounds, cost, qH, cLo, cHi, meanLen, halfSq, upper, lower,
    Finset.sum_range_succ, Nat.factorial]

private theorem cell9 : bounds 0.403125 0.41609375 0.606 0.793 := by
  norm_num [bounds, cost, qH, cLo, cHi, meanLen, halfSq, upper, lower,
    Finset.sum_range_succ, Nat.factorial]

private theorem cell10 : bounds 0.41609375 0.4290625 0.598 0.7873 := by
  norm_num [bounds, cost, qH, cLo, cHi, meanLen, halfSq, upper, lower,
    Finset.sum_range_succ, Nat.factorial]

private theorem cell11 : bounds 0.4290625 0.44203125 0.591 0.7823 := by
  norm_num [bounds, cost, qH, cLo, cHi, meanLen, halfSq, upper, lower,
    Finset.sum_range_succ, Nat.factorial]

private theorem cell12 : bounds 0.44203125 0.455 0.583 0.7767 := by
  norm_num [bounds, cost, qH, cLo, cHi, meanLen, halfSq, upper, lower,
    Finset.sum_range_succ, Nat.factorial]

private theorem covered {l : ℝ} (hl : l ∈ Icc 0.04 0.455) : UpperWitness l := by
  obtain ⟨hs, he⟩ := hl
  rcases le_total l 0.14375 with h|h0
  · exact upperWitness_of_bounds cell0 ⟨hs, h⟩
  rcases le_total l 0.195625 with h|h1
  · exact upperWitness_of_bounds cell1 ⟨h0, h⟩
  rcases le_total l 0.2475 with h|h2
  · exact upperWitness_of_bounds cell2 ⟨h1, h⟩
  rcases le_total l 0.299375 with h|h3
  · exact upperWitness_of_bounds cell3 ⟨h2, h⟩
  rcases le_total l 0.3253125 with h|h4
  · exact upperWitness_of_bounds cell4 ⟨h3, h⟩
  rcases le_total l 0.35125 with h|h5
  · exact upperWitness_of_bounds cell5 ⟨h4, h⟩
  rcases le_total l 0.3771875 with h|h6
  · exact upperWitness_of_bounds cell6 ⟨h5, h⟩
  rcases le_total l 0.39015625 with h|h7
  · exact upperWitness_of_bounds cell7 ⟨h6, h⟩
  rcases le_total l 0.403125 with h|h8
  · exact upperWitness_of_bounds cell8 ⟨h7, h⟩
  rcases le_total l 0.41609375 with h|h9
  · exact upperWitness_of_bounds cell9 ⟨h8, h⟩
  rcases le_total l 0.4290625 with h|h10
  · exact upperWitness_of_bounds cell10 ⟨h9, h⟩
  rcases le_total l 0.44203125 with h|h11
  · exact upperWitness_of_bounds cell11 ⟨h10, h⟩
  exact upperWitness_of_bounds cell12 ⟨h11, he⟩

public theorem verified_parameters (l a : ℝ) (h : centralRange l a) :
    ∃ z, reference l a z ∧ (a = 0.5 → u l 0.5 < u l 0.565*(1-l*z)) := by
  obtain ⟨hl, ha⟩ := h
  have hl₀ : 0 < l := by linarith [hl.1]
  have hl₁ : l < 1 := by linarith [hl.2]
  have ha₀ : 0 < a := by linarith [ha.1]
  have hs := left_sign hl₀ hl.2 ha₀ (by linarith [ha.2])
  by_cases h : a = 0.5
  · subst a
    obtain ⟨r, hr, hr₁, hC, hU⟩ := covered hl
    exact root_of_bracket hl₀ hl₁ ha₀ le_rfl hr hr₁ hs hC (fun _ => hU)
  · exact root_of_bracket hl₀ hl₁ ha₀ le_rfl (by linarith [ha.2] : a ≤ 0.99)
      (by norm_num) hs (right_sign hl₀ hl₁ ha₀ ha.2) (fun he => (h he).elim)

end Sharp.Fixed.Param
