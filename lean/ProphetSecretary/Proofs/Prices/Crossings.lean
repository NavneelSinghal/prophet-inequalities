module

public import ProphetSecretary.Proofs.Prices.CrossingsTime
public import ProphetSecretary.Proofs.Prices.CrossingsSlope
public import ProphetSecretary.Proofs.Prices.CrossingsCover

/-! Counting crossings, ran.tex 427–529. For each fixed subset of
labels the weighted contribution is a primitive up to its cutoff.
Differentiate this finite sum, use the lower bound on the time saved
in the reciprocal slope estimate, and then sum the product bounds. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices
open Crossings

theorem crossings_verified (E : Normal) (h : E.valid) (_hb : E.d < top E)
    (n : ℕ) (hn : 0 < n) (hv : top E < (approx E n).V) :
    let G := approx E n
    ∀ᵐ x ∂volume.restrict (Ioo E.d (top E)), ∀ s ∈ Icc 0 ((data E).σ x),
      ∀ δ, displacement G x δ →
        let φ := (data E).φ x s
        E.q*((1+φ/2)*crossing G δ s - φ/2*crossing G δ 0) ≤ deriv (xiCDF G E.q) x := by
  let G := approx E n
  obtain ⟨hu,hl,hdur⟩ := approx_setup h hn
  let A := hu.finite.toFinset
  have hA : (A : Set ℕ) = G.active := hu.finite.coe_toFinset
  have ha := (Area.d_pos h).trans (Area.d_lt h)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae (regular_ae hu)]
    with x hx hr s hs δ hd
  have hs' : s ≤ cut G A x := hs.2.trans (sigma_le h hn hv hx hA)
  have he := empty_pos hu ha hl ((Area.d_pos h).trans hx.1)
  have hf := full_lt hu hA (hx.2.trans hv)
  have hp : 0 ≤ (data E).φ x s := by
    unfold Data.φ
    split
    · unfold ind
      split <;> simp
    · exact sq_nonneg _
  refine density_bound cover_bound hu hA (Area.q_range h).1.le hr he hf hd ⟨hs.1,hs'⟩ hp ?_
  intro S hS ht r hrt
  have hst := hs'.trans (anti hu hA.subset (Finset.coe_subset.mp (hS.trans hA.symm.subset)) x)
  exact upper_slope hu ha hl hS (hdur S hS).1 ht (at_cut hu hS ht) ⟨hs.1,hst⟩ hrt

end Sharp.Prices
