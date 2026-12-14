module

public import ProphetSecretary.Proofs.FO.SmallCell
public import ProphetSecretary.Proofs.FO.SmallFull
public import ProphetSecretary.Proofs.FO.SmallCheck
public import ProphetSecretary.Proofs.FO.SmallEnvelope

/-! Assemble the finite assertions of free-order.tex:1953–2042.

* SmallCell bounds every pair of cells, with the two degree-79 and
  degree-80 polynomial bounds used by the paper.
* SmallFull computes the unrestricted sum. To avoid a full scan of all
  columns in every row, SmallRow verifies a maximizing column using
  the discrete slopes of the numerators after clearing denominators.
* SmallCheck compares prefix losses with the upper ends of the bins.
  A lower bound on each prefix loss suffices for the strict inequality,
  so it is unnecessary to find the first row at which it holds.
* SmallEnvelope verifies the line comparisons and the two trapezoidal
  sums. Several consecutive bins may share a certificate using the
  loosest endpoint on each side.

These checks retain the grid, scale, and uniform −0.00056 bound in the
paper. The grouping and the checks on the locations of maxima only
reduce the number of arithmetic operations. -/
@[expose] public section
open Real Set
namespace Sharp.FO.Small

theorem certified (hg : root ∈ Ioo (0.74544032:ℝ) 0.74544034) :
    Certified grid grid cells N :=
  ⟨cell_bound,full_bound hg,by decide,by decide,Env.finite (columns_bound hg)⟩

theorem dispersed {n : ℕ} {X : Family n} {a : Fin n → ℝ}
    (hX : Regular X) (ha : Speeds a) (hq : q a ≤ 0.01)
    (hg : root ∈ Ioo (0.74544032:ℝ) 0.74544034) (hJ : J root = 1) :
    (∑ i, a i * (load X root a i - 1) / (1 - 1.45*a i)) < -0.0001*q a :=
  dispersed_of_certified hX ha hq hg hJ (certified hg)

end Sharp.FO.Small
