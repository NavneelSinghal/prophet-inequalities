module

public import ProphetSecretary.Proofs.Games.TrialContactLaw
public import ProphetSecretary.Proofs.Games.FirstReachLaw
public import ProphetSecretary.Proofs.Games.FirstProduct

/-! The cutoff estimate of cap.tex with a countable family of labels
and a continuous stream. For the stream we keep the linear term in
the exponential of the generating function. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Cutoff
open Game

def weight (E : Normal) (δ : ℝ) (i : ℕ) :=
  E.odds i * (E.mean i - E.d) + E.odds i * (E.d-δ) / 2

def stream (E : Normal) (δ : ℝ) :=
  (∫ x, x-E.d ∂E.G.ν) + E.γ * (E.d-δ) / 2

variable {E : Normal} {δ : ℝ}

theorem unit (h : E.valid) : E.G.finiteUnit := ⟨h.1.1,h.2.1,h.2.2.1⟩

theorem d_pos (h : E.valid) : 0 < E.d := h.2.2.2.2.2.2.2.2.2.2.2.1

theorem d_lt (h : E.valid) : E.d < E.a := h.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem labels (h : E.valid) (i : ℕ) (hi : i ∈ E.ordinary.active) :
    E.pᵢ i < 1 ∧ ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d ≤ y := by
  refine ⟨h.2.2.2.2.2.2.2.2.2.1 i hi,?_⟩
  filter_upwards [(h.2.2.2.1.2.2.1 i hi.1).1.2.1,Cal.support_ae _] with y hy hs
  rcases hy.eq_or_lt with he|he
  · exact Or.inl he.symm
  exact Or.inr ((d_lt h).le.trans (Contact.lower h (Or.inr ⟨i,hi,rfl⟩) he hs))

theorem marks (h : E.valid) : ∀ᵐ y ∂E.G.ν, E.d ≤ y := by
  filter_upwards [(First.stream_pos (unit h)).2,Cal.support_ae _] with y hy hs
  exact (d_lt h).le.trans (Contact.lower h (Or.inl rfl) hy hs)

theorem weight_nonneg (h : E.valid) (hδ : δ ∈ Icc 0 (min E.d (1/2))) (i : ℕ)
    (hi : i ∈ E.ordinary.active) : 0 ≤ weight E δ i :=
  add_nonneg (First.coeff_bounds h.2.2.2.1 hi.1 (d_pos h).le (labels h i hi)).1
    (div_nonneg (mul_nonneg (First.odds_nonneg (labels h i hi).1)
      (sub_nonneg.mpr (le_min_iff.mp hδ.2).1)) zero_le_two)

theorem stream_nonneg (h : E.valid) (hδ : δ ∈ Icc 0 (min E.d (1/2))) : 0 ≤ stream E δ :=
  add_nonneg (integral_nonneg_of_ae ((marks h).mono fun _ hy => sub_nonneg.mpr hy))
    (div_nonneg (mul_nonneg measureReal_nonneg
      (sub_nonneg.mpr (le_min_iff.mp hδ.2).1)) zero_le_two)

theorem summable_weight (h : E.valid) (_hδ : δ ∈ Icc 0 (min E.d (1/2))) :
    Summable (fun i : E.ordinary.active => weight E δ i) := by
  have ha := First.odds_sum (S := E.ordinary.active) (unit h) (fun _ hi => hi.1) (labels h)
  have he : Summable (fun i : E.ordinary.active => E.odds i * (E.mean i - E.d)) :=
    Summable.of_nonneg_of_le
      (fun i => (First.coeff_bounds h.2.2.2.1 i.property.1 (d_pos h).le (labels h _ i.property)).1)
      (fun i => (First.coeff_bounds h.2.2.2.1 i.property.1 (d_pos h).le (labels h _ i.property)).2)
      (ha.mul_right E.G.V)
  exact he.add ((ha.mul_right (E.d-δ)).div_const 2)

end Sharp.PS.Cutoff
