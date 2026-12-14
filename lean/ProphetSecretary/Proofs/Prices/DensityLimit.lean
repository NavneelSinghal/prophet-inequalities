module

public import ProphetSecretary.Proofs.Prices.DensityLimitWeak
public import ProphetSecretary.Proofs.Prices.DensityDom

/-! The density bound for the original price law, ran.tex:717–730. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical Topology
namespace Sharp.Prices.Density

theorem transfer {E : Normal} (h : E.valid) (hb : E.d < top E)
    {s : ℝ → ℝ} (hs : (data E).lowerTime s)
    (hfinite : ∀ᶠ n in atTop, ∀ᵐ x ∂volume.restrict (Ioo E.d (top E)),
      (data E).density s x ≤ deriv (xiCDF (approx E n) E.q) x) :
    ∀ᵐ x ∂volume.restrict (Ioo E.d (top E)), (data E).density s x ≤ deriv (E.G.R 1) x :=
  transfer_of_survival h hb hs hfinite (survival h)

end Sharp.Prices.Density
