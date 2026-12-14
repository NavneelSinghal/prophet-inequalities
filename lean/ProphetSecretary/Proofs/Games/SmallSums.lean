module

public import ProphetSecretary.Proofs.Games.SmallData
import Mathlib.Analysis.Normed.Group.Tannery

/-! Estimates for the expected marks lost in truncation. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud

namespace Sharp.PS.Small
open Game

variable {G F : Game} {b u : ℝ} {μ ν : Law}

theorem missing_nonneg (m i : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ missing m i x := by
  unfold missing
  split
  · exact le_min hx (Cut.cutoff_pos m).le
  · exact hx

private theorem missing_le (m i : ℕ) (x : ℝ) : missing m i x ≤ x := by
  unfold missing
  split
  · exact min_le_left _ _
  · exact le_rfl

private theorem missing_meas (m i : ℕ) : Measurable (missing m i) := by
  unfold missing
  exact Measurable.ite (MeasurableSet.const _) (measurable_id.min measurable_const) measurable_id

private theorem missing_bound (m i : ℕ) (hn : 0 ≤ᵐ[μ] (id : ℝ → ℝ)) :
    ∀ᵐ x ∂μ, ‖missing m i x‖ ≤ x := by
  filter_upwards [hn] with x hx
  change 0 ≤ x at hx
  rw [Real.norm_eq_abs,abs_of_nonneg (missing_nonneg m i hx)]
  exact missing_le _ _ _

private theorem missing_int (m i : ℕ) (hn : 0 ≤ᵐ[μ] (id : ℝ → ℝ)) (hi : Integrable id μ) :
    Integrable (missing m i) μ :=
  hi.mono' (missing_meas m i).aestronglyMeasurable (missing_bound m i hn)

private theorem label_offer (h : G.Enlarged) (i : G.active) : Offer (G.law i) :=
  (h.1.choose_spec.2.2.1 i i.2).1

theorem missing_int_nonneg (h : G.Enlarged) (m : ℕ) (i : G.active) :
    0 ≤ ∫ x, missing m i x ∂G.law i :=
  integral_nonneg_of_ae ((label_offer h i).2.1.mono fun _ hx => missing_nonneg m i hx)

private theorem missing_int_le (h : G.Enlarged) (m : ℕ) (i : G.active) :
    (∫ x, missing m i x ∂G.law i) ≤ ∫ x, x ∂G.law i := by
  have ho := label_offer h i
  exact integral_mono (missing_int m i ho.2.1 ho.2.2) ho.2.2 (missing_le m i)

theorem missing_summable (h : G.Enlarged) (hm : Means G) (m : ℕ) :
    Summable (fun i : G.active => ∫ x, missing m i x ∂G.law i) :=
  Summable.of_nonneg_of_le (missing_int_nonneg h m) (missing_int_le h m) hm.1

private theorem changed_integral (hμ : Offer μ) (hν : Offer ν)
    (he : ν.restrict (Ioi b) = μ.restrict (Ioi b)) {f : ℝ → ℝ}
    (hi : Integrable f μ) (hj : Integrable f ν) (hn : ∀ x ≥ 0, 0 ≤ f x) (hl : ∀ x, f x ≤ x) :
    (∫ x, f x ∂ν) ≤ (∫ x, f x ∂μ) + ∫ x in Iic b, x ∂ν := by
  rw [← integral_add_compl (measurableSet_Ioi (a := b)) hj,compl_Ioi,he]
  exact add_le_add (integral_mono_measure Measure.restrict_le_self
    (hμ.2.1.mono fun x hx => hn x hx) hi)
    (integral_mono hj.integrableOn hν.2.2.integrableOn hl)

theorem sums (h : G.Extremal) (hm : Means G) (hc : G.lowChange b u F) (_hb : 0 < b) :
    Means F ∧ (∀ m, labels F m ≤ labels G m + u) ∧ (∀ m, streams F m ≤ streams G m) := by
  obtain ⟨hf,ha,_,he,hν,_,hu,hs⟩ := hc
  have ho (i : G.active) : Offer (F.law i) :=
    (hf.1.choose_spec.2.2.1 i (ha.symm.subset i.2)).1
  have hm' : Means F := by
    refine ⟨?_,hm.2.mono_measure hν⟩
    rw [ha]
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg_of_ae (ho i).2.1) ?_ (hm.1.add hs)
    intro i
    have hg := label_offer h.1 i
    exact changed_integral hg (ho i) (he i i.2) hg.2.2 (ho i).2.2
      (fun _ hx => hx) (fun _ => le_rfl)
  refine ⟨hm',fun m => ?_,fun m => ?_⟩
  · have hs' := missing_summable hf hm' m
    rw [ha] at hs'
    rw [labels,ha]
    refine le_trans ?_ (add_le_add le_rfl hu)
    rw [labels,← (missing_summable h.1 hm m).tsum_add hs]
    refine hs'.tsum_le_tsum (fun i => ?_) ((missing_summable h.1 hm m).add hs)
    have hg := label_offer h.1 i
    exact changed_integral hg (ho i) (he i i.2) (missing_int m i hg.2.1 hg.2.2)
      (missing_int m i (ho i).2.1 (ho i).2.2) (fun _ hx => missing_nonneg m i hx) (missing_le m i)
  · have hn : 0 ≤ᵐ[G.ν] (id : ℝ → ℝ) := h.1.1.choose_spec.2.2.2.1.mono fun _ hx => hx.1
    apply integral_mono_measure hν (hn.mono fun _ hx => le_min hx (Cut.cutoff_pos m).le)
    refine hm.2.mono' (measurable_id.min measurable_const).aestronglyMeasurable ?_
    filter_upwards [hn] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min hx (Cut.cutoff_pos m).le)]
    exact min_le_left _ _

private theorem min_limit (hn : 0 ≤ᵐ[μ] (id : ℝ → ℝ)) (hi : Integrable id μ) :
    Tendsto (fun m => ∫ x, min x (Cut.cutoff m) ∂μ) atTop (𝓝 0) := by
  rw [← integral_zero ℝ ℝ (μ := μ)]
  refine tendsto_integral_of_dominated_convergence id
    (fun _ => (measurable_id.min measurable_const).aestronglyMeasurable) hi ?_ ?_
  · intro m
    filter_upwards [hn] with x hx
    change 0 ≤ x at hx
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min hx (Cut.cutoff_pos m).le)]
    exact min_le_left _ _
  · filter_upwards [hn] with x hx
    simpa only [min_eq_right (show 0 ≤ x from hx)] using
      (tendsto_const_nhds (x := x)).min Cut.cutoff_tendsto

theorem sums_limit (h : G.Extremal) (hm : Means G) :
    Tendsto (labels G) atTop (𝓝 0) ∧ Tendsto (streams G) atTop (𝓝 0) := by
  have hn : 0 ≤ᵐ[G.ν] (id : ℝ → ℝ) := h.1.1.choose_spec.2.2.2.1.mono fun _ hx => hx.1
  refine ⟨?_,min_limit hn hm.2⟩
  have ht (i : G.active) :
      Tendsto (fun m => ∫ x, missing m i x ∂G.law i) atTop (𝓝 0) := by
    have ho := label_offer h.1 i
    refine (min_limit ho.2.1 ho.2.2).congr' ?_
    filter_upwards [eventually_gt_atTop (i : ℕ)] with m hmi
    simp only [missing,ite_eq_left hmi]
  have hb (m : ℕ) (i : G.active) :
      ‖∫ x, missing m i x ∂G.law i‖ ≤ ∫ x, x ∂G.law i := by
    rw [Real.norm_eq_abs,abs_of_nonneg (missing_int_nonneg h.1 m i)]
    exact missing_int_le h.1 m i
  change Tendsto (fun m => ∑' i : G.active, ∫ x, missing m i x ∂G.law i) atTop (𝓝 0)
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
    (f := fun m (i : G.active) => ∫ x, missing m i x ∂G.law i) (g := fun _ => 0)
    hm.1 ht (.of_forall hb)

end Sharp.PS.Small
