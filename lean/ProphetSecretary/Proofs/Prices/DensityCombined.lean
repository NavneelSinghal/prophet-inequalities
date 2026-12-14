module

public import ProphetSecretary.Proofs.Prices.DensityLimit
public import ProphetSecretary.Proofs.Prices.DensityMoment
public import ProphetSecretary.Proofs.Prices.DensityResidual
public import ProphetSecretary.Proofs.Prices.DensityValue
public import ProphetSecretary.Proofs.Prices.Crossings

/-! The density bound for arbitrary measurable lower times,
ran.tex:642–730. The approximation preserves the law of the maximum,
so its logarithmic tail determines the very same loss bound for every n. -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Classical Topology
namespace Sharp.Prices

namespace Density

theorem finite_density {E : Normal} (h : E.valid) (hb : E.d < top E)
    {s : ℝ → ℝ} (hs : (data E).lowerTime s) {n : ℕ} (hn : 0 < n)
    (ht : top E < (approx E n).V) :
    ∀ᵐ x ∂volume.restrict (Ioo E.d (top E)),
      (data E).density s x ≤ deriv (xiCDF (approx E n) E.q) x := by
  let G := approx E n
  let u := data E
  obtain ⟨hu,hy,hl⟩ := Crossings.approx_basic h hn
  obtain ⟨N,hN,hv⟩ := moments h hn
  let : Fintype G.active := hu.finite.fintype
  have ha : 0 < u.a := (Area.d_pos h).trans (Area.d_lt h)
  have hV : u.a ≤ u.V := (Area.a_le h hb (Area.top_support h)).trans (Area.top_le h)
  have hl' : (∑ i : G.active, rate G i) = u.l := (tsum_fintype _).symm.trans hl
  have hn' : (∑ i : G.active, N i) = u.K - u.l*u.a := (tsum_fintype _).symm.trans hN
  filter_upwards [ae_restrict_mem measurableSet_Ioo,crossings_verified E h hb n hn ht]
    with x hx hc
  have htime := hs.2 x hx
  have hs' : s x ∈ Icc 0 1 :=
    ⟨htime.1,htime.2.trans (Crossings.sigma_lt h hn ht hx).le⟩
  have hd : displacement G x (shift u G x) :=
    shift_valid hu ha hl hy (fun i hi => (hv i hi).1) ((Area.d_pos h).trans hx.1)
  have he := density_product (rate_nonneg h) hu.success_lt hd hs' hl'
    (residual_sum hu ha.le hV hs'.1 hl' hn' hv)
  rw [Area.q_eq h] at he
  unfold Data.density
  rw [Area.q_eq h]
  exact he.trans (hc (s x) htime _ hd)

end Density

/-- ps/ran.tex:642 · lemma ran:combined -/
theorem ordinary_density_verified (E : Normal) (h : E.valid) (hb : E.d < top E)
    (s : ℝ → ℝ) (hs : (data E).lowerTime s) :
    ∀ᵐ x ∂volume.restrict (Ioo E.d (top E)), (data E).density s x ≤ deriv (E.G.R 1) x := by
  refine Density.transfer h hb hs ?_
  filter_upwards [Density.eventually_top h,eventually_gt_atTop 0] with n ht hn
  exact Density.finite_density h hb hs hn ht

end Sharp.Prices
