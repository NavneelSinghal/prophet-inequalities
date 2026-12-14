module

import all ProphetSecretary.Proofs.Games.FlowAverage
public import ProphetSecretary.Proofs.Games.FlowState
public import ProphetSecretary.Proofs.Games.Refresh

/-! Average over the actual pending labels by conditioning on each
independent clock. The mark law and the stream need not be changed. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Percentile
open Game Flow

variable {G : Game} {B s : ℝ} {i : ℕ} {A : Finset ℕ}

private def still (A : Finset ℕ) (s : ℝ) (w : Sample) :=
  {i ∈ (A:Set ℕ) | 1-s < (w.1 i).1}

private theorem still_insert (A : Finset ℕ) (i : ℕ) (s : ℝ) (w : Sample) :
    still (insert i A) s w =
      if 1-s < (w.1 i).1 then insert i (still A s w) else still A s w := by
  ext j
  by_cases hj : j = i
  · subst j
    split <;> simp_all [still]
  · split <;> simp [still,hj]

private theorem still_refresh (hi : i ∉ A) (s : ℝ) (p : ℝ × ℝ) (w : Sample) :
    still (insert i A) s (refresh i p w) =
      if 1-s < p.1 then insert i (still A s w) else still A s w := by
  have he : still A s (refresh i p w) = still A s w := by
    ext j
    by_cases hj : j = i
    · simp [hj,still,hi]
    · simp [still,refresh,hj]
  rw [still_insert,he]
  simp [refresh]

theorem pending_integrable (h : G.bounded B) (A : Finset ℕ) (s : ℝ) (f : Set ℕ → ℝ) :
    Integrable (fun w => f {i ∈ (A:Set ℕ) | 1-s < (w.1 i).1}) G.sample := by
  have := sample_prob h
  change Integrable (fun w => f (still A s w)) G.sample
  induction A using Finset.induction_on generalizing f with
  | empty => simp [still]
  | @insert i A hi ih =>
    let U := {w : Sample | 1-s < (w.1 i).1}
    have hu : MeasurableSet U := measurableSet_lt measurable_const
      ((measurable_pi_apply i).comp measurable_fst).fst
    refine (((ih (fun S => f (insert i S))).indicator hu).add
      ((ih f).indicator hu.compl)).congr ?_
    filter_upwards with w
    rw [still_insert]
    by_cases hw : 1-s < (w.1 i).1 <;> simp [U,hw,indicator]

private theorem clock_average (h : G.bounded B) (i : ℕ) (hs : s ∈ Ioc (0:ℝ) 1) (a b : ℝ) :
    (∫ p, if 1-s < p.1 then b else a ∂G.clocks i) = (1-s) * a + s * b := by
  have := clocks_prob h i
  let U : Set (ℝ × ℝ) := Prod.fst ⁻¹' Ioi (1-s)
  have hu : MeasurableSet U := measurable_fst measurableSet_Ioi
  have he : (G.clocks i).real U = s := by
    rw [show U = _ from rfl, (clock_fst h i).measureReal_preimage measurableSet_Ioi.nullMeasurableSet,
      uniform,measureReal_def,Measure.restrict_apply measurableSet_Ioi]
    have hi : Ioi (1-s) ∩ Ioc (0:ℝ) 1 = Ioc (1-s) 1 := by
      ext t
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun ht =>
        ⟨ht.1,(sub_nonneg.mpr hs.2).trans_lt ht.1,ht.2⟩⟩
    rw [hi,← measureReal_def,Real.volume_real_Ioc,sub_sub_cancel,max_eq_left hs.1.le]
  have hf : (fun p : ℝ × ℝ => if 1-s < p.1 then b else a) =
      Uᶜ.indicator (fun _ => a) + U.indicator (fun _ => b) := by
    ext p
    by_cases hp : 1-s < p.1 <;> simp [indicator,U,hp]
  rw [hf,integral_add' ((integrable_const a).indicator hu.compl)
    ((integrable_const b).indicator hu),integral_indicator_const a hu.compl,
    integral_indicator_const b hu,probReal_compl_eq_one_sub hu,he,smul_eq_mul,smul_eq_mul]

/-- Every label is still pending with probability s, independently.
The two terms in Flow.average_insert are obtained by integrating the
fresh clock above and below the cutoff 1-s. -/
theorem pending_average (h : G.bounded B) (A : Finset ℕ) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1)
    (f : Set ℕ → ℝ) :
    (∫ w, f {i ∈ (A:Set ℕ) | 1-s < (w.1 i).1} ∂G.sample) =
      Flow.average A (fun S _ => f (S:Set ℕ)) s := by
  have := sample_prob h
  change (∫ w, f (still A s w) ∂G.sample) = _
  induction A using Finset.induction_on generalizing f with
  | empty => simp [still,Flow.average_empty]
  | @insert i A hi ih =>
    have := clocks_prob h i
    let g (w : Sample) := f (still (insert i A) s w)
    have hg : Integrable g G.sample := pending_integrable h _ _ _
    have mp := refresh_map h i
    have hh := mp.integrable_comp_of_integrable hg
    have hp : (∫ w, g w ∂G.sample) =
        ∫ p, ∫ w, g (refresh i p w) ∂G.sample ∂G.clocks i := by
      nth_rw 1 [← mp.map_eq]
      rw [integral_map mp.measurable.aemeasurable (by rw [mp.map_eq]; exact hg.aestronglyMeasurable)]
      exact integral_prod _ hh
    rw [Flow.average_insert hi]
    refine hp.trans ?_
    refine Eq.trans ?_ (clock_average h i hs _ _)
    apply integral_congr_ae
    filter_upwards with p
    simp only [g,still_refresh hi]
    split
    · simpa only [Finset.coe_insert] using ih (fun S => f (insert i S))
    · exact ih f

end Sharp.PS.Percentile
