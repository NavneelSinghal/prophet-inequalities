module

public import ProphetSecretary.Proofs.Prices
public import ProphetSecretary.Proofs.Prices.OrdinaryAssemble
public import ProphetSecretary.Proofs.Prices.OrdinaryZ
public import ProphetSecretary.Proofs.FixedOffer
public import ProphetSecretary.Proofs.Fixed.DiscreteStage
public import ProphetSecretary.Proofs.Games.Limiting
public import ProphetSecretary.Proofs.Games.Approximation

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.PS

/-- ps/ran.tex:8 · lemma lem:ranbase -/
theorem constant_distinguished (E : Normal) (h : E.valid) : E.constant := by
  exact Prices.Ordinary.finish h (Prices.Ordinary.trial_Z h)

/-- ps/fix.tex:8 · theorem thm:fixed -/
theorem ordinary_excess (E : Normal) (h : E.valid) (hd : E.constant)
    (hl : E.rate ∈ Icc 0.04 0.65) :
    C * E.G.P + 0.000001 * (∑' i : E.ordinary.active, E.pᵢ i * E.kᵢ i) ≤ E.G.V ∧
    c = C ∧ ∀ i ∈ E.ordinary.active, E.pᵢ i = 0 := by
  have hx : C * E.G.P + 0.000001 * (∑' i : E.ordinary.active, E.pᵢ i * E.kᵢ i) ≤ E.G.V := by
    exact Fixed.Discrete.verified Fixed.central_comparison Fixed.direct_integral h hd hl
      window_guarantees.1
  exact ⟨hx, consequences_of_excess E h hx⟩

/-- ps/intro.tex:23 · theorem thm:main -/
theorem sharp_secretary : c = C ∧ ∀ (n : ℕ), 1 ≤ n → c < psAt n := by
  have hfixed (E : Normal) (h : E.valid) : c = C ∧ ∀ i ∈ E.ordinary.active, E.pᵢ i = 0 :=
    (ordinary_excess E h (constant_distinguished E h)
      (Ioo_subset_Icc_self (truncated_moment E h).2.2.2.2)).2
  obtain ⟨E,h⟩ := normalized.1
  exact ⟨(hfixed E h).1,strict_of_attainment normalized.2 (fun F hF => (hfixed F hF).2)⟩

/-- ps/conclusion.tex:10 · corollary cor:finiteapprox -/
theorem finite_approximations : (∃ d ν, limiting d ν) ∧
    ∀ d ν, limiting d ν →
      Tendsto (fun m => secretary (approximant d ν m) / prophet (approximant d ν m)) atTop (𝓝 c) := by
  constructor
  · obtain ⟨E,h⟩ := normalized.1
    have hr := (truncated_moment E h).2.2.2.2
    have hd := constant_distinguished E h
    obtain ⟨_,he,hl⟩ := ordinary_excess E h hd (Ioo_subset_Icc_self hr)
    exact ⟨_,_,limiting_of_no_labels h hd hl hr he restricted_stream.2⟩
  · exact fun _ _ h => Approximation.ratios h slot_estimate

end Sharp.PS
