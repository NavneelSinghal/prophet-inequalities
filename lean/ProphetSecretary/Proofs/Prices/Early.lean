module

public import ProphetSecretary.Proofs.Prices.EarlyProposal
public import ProphetSecretary.Proofs.Prices.EarlyCost

/-! The two bounds on the probability and the loss of an early selection,
ran.tex 1025–1131. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices

open PS

theorem early_selection_verified (E : Normal) (h : E.valid) (hb : E.d < top E) :
    pre E ≤ (data E).preMax ∧ (data E).comparison := by
  have hp : pre E ≤ (data E).preMax :=
    le_min (Early.pre_le h) ((Early.pre_cost h hb).trans (Early.cost_count h hb))
  have hc : c ≤ high := first_bound.2.1.trans restricted_stream.1.le
  exact ⟨hp,(Early.loss_cost h hb).trans
    (sub_le_sub (Early.cost_loss h hb) (Early.reject_ge h hb hp hc))⟩

end Sharp.Prices
