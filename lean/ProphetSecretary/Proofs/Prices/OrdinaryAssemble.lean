module

public import ProphetSecretary.Proofs.Prices.OrdinaryChord
public import ProphetSecretary.Proofs.Prices.OrdinaryDensity
public import ProphetSecretary.Proofs.Prices.OrdinaryK
public import ProphetSecretary.Proofs.Prices.OrdinaryMass
public import ProphetSecretary.Proofs.Prices
public import ProphetSecretary.Proofs.Games.MassEstimates
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Ordinary
open Game PS
variable {E : Normal} {x : ℝ} {n : ℕ}

theorem finish (h : E.valid) (hZ : ∀ _ : E.d < top E,
    let u := data E
    u.g*u.p*u.q*(u.Z-(u.a-u.d)) ≤ 2*u.Z*pos (u.a-u.db)^2) : E.constant := by
  by_cases hb : E.d < top E
  · exfalso
    obtain ⟨ht,hv,hv',hV,hl⟩ := truncated_moment E h
    have hl' := hv'.trans_le hv
    have hq := (remaining_rates E h).1
    have hc : c ∈ Icc 0.72 high :=
      ⟨window_guarantees.1,first_bound.2.1.trans restricted_stream.1.le⟩
    have hr := ranges h hb hl hc hq ⟨hl',hV⟩
    apply incompatible (data E) hr
    · obtain ⟨_,_,_,hi,_,_,hu,hm⟩ := area E h hb
      obtain ⟨hv₁,hv₂⟩ := chord_bounds h hb ht
      obtain ⟨hk,ho⟩ := K_bounds h hb
      refine ⟨hi,hu,hm,hv₁,hk,ho,hv₂,?_⟩
      intro hd δ hδ hK
      rw [Area.q_eq h]
      have hcut := PS.cutoff E h hd δ hδ hK
      exact hcut.1.trans hcut.2
    · exact densities h hb (ordinary_density E h hb)
    · exact ⟨mass_of_estimates h hl' hV (PS.Mass.estimates h le_rfl),
        hZ hb,(early_selection E h hb).2⟩
  · exact constant_of_top_le h (le_of_not_gt hb)


end Sharp.Prices.Ordinary
