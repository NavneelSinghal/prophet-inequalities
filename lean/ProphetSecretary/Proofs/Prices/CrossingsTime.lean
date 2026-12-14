module

public import ProphetSecretary.Proofs.Prices.CrossingsDeriv
public import ProphetSecretary.Proofs.Prices.CrossingsApprox

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Crossings
open Game PS Flow Movement
variable {G : Game} {A S T : Finset ℕ} {x y s t q : ℝ}

theorem sigma_le {E : Normal} {n : ℕ} (h : E.valid) (hn : 0 < n)
    (hv : top E < (approx E n).V) (hx : x ∈ Ioo E.d (top E))
    (hA : (A : Set ℕ) = (approx E n).active) :
    (data E).σ x ≤ cut (approx E n) A x := by
  obtain ⟨hu,_,ht⟩ := approx_setup h hn
  exact ((ht A hA.subset).2 x hx.1).resolve_right (full_lt hu hA (hx.2.trans hv)).not_ge

theorem sigma_lt {E : Normal} {n : ℕ} (h : E.valid) (hn : 0 < n)
    (hv : top E < (approx E n).V) (hx : x ∈ Ioo E.d (top E)) : (data E).σ x < 1 := by
  have hu := (approx_setup h hn).1
  have hA := hu.finite.coe_toFinset
  exact (sigma_le h hn hv hx hA).trans_lt (full_lt hu hA (hx.2.trans hv))

end Sharp.Prices.Crossings
