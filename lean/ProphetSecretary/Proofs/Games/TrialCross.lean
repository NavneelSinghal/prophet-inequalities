module

public import ProphetSecretary.Proofs.Games.Slope

/-! No ties when sampling offers and computing their rejection prices use different games. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical Topology Sharp.Cloud

namespace Sharp.Game
open PS

variable {G R : Game} {B BR : ℝ}

theorem no_ties_cross (h : G.bounded B) (hr : R.bounded BR) (hrb : R.bonus = 0)
    (hrj : 0 < R.J) (hra : R.active = G.active) :
    ∀ᵐ w ∂G.sample, ∀ e ∈ R.events w, amount e ≠ Cut.priceAt R w e := by
  have := clocks_prob h
  have := batches_prob h
  have := sample_prob h
  have hm := Cut.measurable_v hr hrb
  have hind (j : ℕ) (ν : Law) [IsProbabilityMeasure ν] :
      ∀ᵐ z ∂(Measure.infinitePi G.clocks).prod (uniform.prod ν),
        z.2.2 ≠ R.trialPrice j z.1 z.2.1 := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_snd.snd
      (NoTies.trial_meas hm j measurable_fst measurable_snd.fst)).compl).mpr ?_
    refine .of_forall fun w => ?_
    have hme : MeasurableSet {p : ℝ × ℝ | p.2 ≠ R.trialPrice j w p.1} :=
      (measurableSet_eq_fun measurable_snd
        (NoTies.trial_meas hm j measurable_const measurable_fst)).compl
    refine (Measure.ae_prod_iff_ae_ae hme).mpr ?_
    exact (Measure.ae_ae_comm (p := fun t x => x ≠ R.trialPrice j w t) hme).mpr
      (.of_forall fun x => NoTies.fixed hr (Time.strict hr hrj hrb) j w x)
  have hl (i : ℕ) (hi : i ∈ G.active) :
      ∀ᵐ w ∂G.sample, (w.1 i).2 ≠ R.trialPrice (i+1) w.1 (w.1 i).1 := by
    have := (h.2.2.1 i hi).1.1
    have mp := (refresh_map h i).comp (Slots.swap_mp G.sample (G.clocks i))
    have hs : MeasurableSet {w : Sample | (w.1 i).2 ≠ R.trialPrice (i+1) w.1 (w.1 i).1} :=
      (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst).snd
        (NoTies.trial_meas hm _ measurable_fst ((measurable_pi_apply i).comp measurable_fst).fst)).compl
    rw [← mp.map_eq,ae_map_iff mp.measurable.aemeasurable hs]
    have hp : MeasurePreserving (fun z : Sample × ℝ × ℝ => (z.1.1,z.2))
        (G.sample.prod (G.clocks i)) ((Measure.infinitePi G.clocks).prod (uniform.prod (G.law i))) := by
      have hc : G.clocks i = uniform.prod (G.law i) := by simp [clocks,hi]
      rw [hc]
      exact measurePreserving_fst.prod (MeasurePreserving.id _)
    filter_upwards [hp.quasiMeasurePreserving.ae (hind (i+1) (G.law i))] with z hz
    simpa [Function.comp_def,refresh,NoTies.updated] using hz
  have hs (k n : ℕ) :
      ∀ᵐ w ∂G.sample, ((w.2 k).2 n).2 ≠ R.trialPrice 0 w.1 ((w.2 k).2 n).1 := by
    have := band_finite h k
    let ν := normalize (G.ν.restrict (band k))
    have hp : MeasurePreserving (fun b : Batch => b.2 n) (G.batches k) (uniform.prod ν) :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => uniform.prod ν) n).comp measurePreserving_snd
    have mp := (MeasurePreserving.id (Measure.infinitePi G.clocks)).prod
      (hp.comp (measurePreserving_eval_infinitePi G.batches k))
    exact mp.quasiMeasurePreserving.ae (hind 0 ν)
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hl i),
    ae_all_iff.mpr fun k => ae_all_iff.mpr (hs k)] with w hw hp e he
  rw [Cut.priceAt,price_eq_trial]
  rcases he with ⟨i,hi,rfl⟩|⟨p,hs,rfl⟩
  · exact hw i (hra.subset hi)
  · obtain ⟨k,n,_,rfl⟩ := mem_iUnion.mp hs
    exact hp k n

end Sharp.Game
