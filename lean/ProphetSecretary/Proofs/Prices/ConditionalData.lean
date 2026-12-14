module

public import ProphetSecretary.Prices
public import ProphetSecretary.Proofs.Games.TrialCutoffData
public import ProphetSecretary.Proofs.Games.FirstFormula
public import ProphetSecretary.Proofs.Games.Rate

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Conditional
open Game PS

def shifted (E : Normal) : Normal := ⟨E.ordinary,E.a,E.a⟩

variable {E : Normal}

theorem unit (h : E.valid) : (shifted E).G.finiteUnit := by
  have he : E.G.subset E.ordinary.active 1 = E.ordinary := by

    simp [Game.subset,Normal.ordinary,Game.without]
  refine ⟨⟨⟨_,bounded_without h.2.2.2.1 1⟩,h.1.1.2⟩,h.2.1,?_⟩
  change E.ordinary.finiteCount
  rw [← he]
  exact (E.G.intensity_subset E.ordinary.active (right_mem_Icc.mpr zero_le_one) _).trans_lt
    h.2.2.1

theorem a_pos (h : E.valid) : 0 < (shifted E).d :=
  (Cutoff.d_pos h).trans (Cutoff.d_lt h)

theorem labels (h : E.valid) (i : ℕ) (hi : i ∈ E.ordinary.active) :
    (shifted E).pᵢ i < 1 ∧ ∀ᵐ y ∂(shifted E).G.law i, y = 0 ∨ (shifted E).d ≤ y := by
  refine ⟨(Cutoff.labels h i hi).1,?_⟩
  change ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.a ≤ y
  filter_upwards [(h.2.2.2.1.2.2.1 i hi.1).1.2.1,Cal.support_ae _] with y hy hs
  rcases hy.eq_or_lt with he|he
  · exact Or.inl he.symm
  exact Or.inr (Contact.lower h (Or.inr ⟨i,hi,rfl⟩) he hs)

theorem marks (h : E.valid) : ∀ᵐ y ∂(shifted E).G.ν, (shifted E).d ≤ y := by
  change ∀ᵐ y ∂E.G.ν, E.a ≤ y
  filter_upwards [(First.stream_pos (Cutoff.unit h)).2,Cal.support_ae _] with y hy hs
  exact Contact.lower h (Or.inl rfl) hy hs

end Sharp.Prices.Conditional
