module

public import ProphetSecretary.Proofs.Prices.Approx
import all ProphetSecretary.Proofs.Prices.AreaStrictPrice

/-! At the full horizon all clocks are still pending almost surely.
The fixed-time approximation of prices therefore gives convergence of
the original stopping values. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Density
open Game PS

private theorem all_pending {G : Game} {B : ℝ} (h : G.bounded B) :
    ∀ᵐ w ∂G.sample, G.pending w (1-1) = G.active := by
  filter_upwards [times_ae h] with w hw
  ext i
  refine ⟨fun hi => hi.1,fun hi => ⟨hi,?_⟩⟩
  rw [sub_self]
  exact (hw _ (mem_events.mpr ⟨.inl i,hi,rfl⟩)).1

theorem V_limit {E : Normal} (h : E.valid) :
    Tendsto (fun n => (approx E n).V) atTop (𝓝 E.ordinary.V) := by
  obtain ⟨μ,hμ,ht⟩ := Approx.paths h
  have ho := Approx.ordinary_bound h
  rw [tendsto_iff_dist_tendsto_zero]
  refine (ht 1 ⟨zero_lt_one,le_rfl⟩).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  let G := approx E n
  have hb : G.bounded E.G.V := Approx.approx_bound h hn
  have hp : MeasurePreserving Prod.fst (μ n) G.sample := ⟨measurable_fst,(hμ n hn).1⟩
  have hq : MeasurePreserving Prod.snd (μ n) E.ordinary.sample := ⟨measurable_snd,(hμ n hn).2⟩
  have : IsProbabilityMeasure (μ n) :=
    (Measure.isProbabilityMeasure_map_iff hp.measurable.aemeasurable).mp
      (by rw [hp.map_eq]; exact sample_prob hb)
  have he : fail G G.active 1 = fail E.ordinary E.ordinary.active 1 := by
    have hz : positiveMarks G.ν E.G.V := by rw [show G.ν = 0 from rfl]; simp [positiveMarks]
    rw [Approx.fail_full hb hz,Approx.fail_full ho (Approx.positive h)]
    exact congrArg (fun m : Law => m.real (Iic 0)) (Approx.maximum_eq h n hn)
  refine Eq.trans ?_ (show (∫ _ : Sample × Sample, dist G.V E.ordinary.V ∂μ n) =
    dist G.V E.ordinary.V by simp)
  apply integral_congr_ae
  filter_upwards [hp.quasiMeasurePreserving.ae (all_pending hb),
    hq.quasiMeasurePreserving.ae (all_pending ho)] with z hz hz'
  change |Prices.price G 1 z.1 - Prices.price E.ordinary 1 z.2| +
    |probLeft G 1 z.1 - probLeft E.ordinary 1 z.2| = _
  rw [Prices.price,Prices.price,probLeft,probLeft,hz,hz',he]
  simp [Game.v,Game.subset,Real.dist_eq]

theorem eventually_top {E : Normal} (h : E.valid) :
    ∀ᶠ n in atTop, top E < (approx E n).V := by
  have ht : top E < E.ordinary.V := by
    have he : E.G.subset E.ordinary.active 1 = E.ordinary := by
      simp [Game.subset,Normal.ordinary,Game.without]
    rw [← he]
    exact Area.full_value h
  exact (V_limit h).eventually (lt_mem_nhds ht)

end Sharp.Prices.Density
