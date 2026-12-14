module

public import ProphetSecretary.FixedOffer
public import Mathlib.MeasureTheory.Measure.Stieltjes

/-! The ordinary log measures in fix.tex, lines 69–82. We use the
Stieltjes measure of log F, extended constantly to the left of zero.
Right continuity assigns each jump to its original amount, so the
open upper tails have the prescribed values even at atoms. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology

namespace Sharp.Fixed

private theorem tail_cont (μ : Law) [IsFiniteMeasure μ] (x : ℝ) :
    ContinuousWithinAt (fun z => μ.real (Ioi z)) (Ici x) x := by
  let f (z : ℝ) := (Ioi z).indicator (1 : ℝ → ℝ)
  have he : (fun z => μ.real (Ioi z)) = (fun z => ∫ y, f z y ∂μ) :=
    funext fun _ => (integral_indicator_one measurableSet_Ioi).symm
  rw [he]
  refine tendsto_integral_filter_of_dominated_convergence (F := f) (f := f x) (fun _ => 1)
    (.of_forall fun _ => (measurable_const.indicator measurableSet_Ioi).aestronglyMeasurable)
    (.of_forall fun z => .of_forall fun y => ?_) (integrable_const _) (.of_forall fun y => ?_)
  · by_cases hy : z < y <;> simp [f,hy]
  · refine tendsto_const_nhds.congr' ?_
    by_cases h : x < y
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with z hz
      simp only [f,indicator,mem_Ioi,h,show z < y from hz]
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hh := (le_trans (le_of_not_gt h) (show x ≤ z from hz)).not_gt
      simp only [f,indicator,mem_Ioi,h,hh]

theorem log_measure_exists {μ : Law} {d V : ℝ} (hμ : Offer μ) (hd : 0 ≤ d)
    (hp : μ.real (Ioi 0) < 1) (hg : ∀ᵐ y ∂μ, y = 0 ∨ d < y) (hu : ∀ᵐ y ∂μ, y ≤ V) :
    ∃ ν : Law, ν univ < ⊤ ∧ (∀ᵐ y ∂ν, d < y) ∧
      (∀ x ≥ (0:ℝ), ν.real (Ioi x) = -log (1-μ.real (Ioi x))) ∧
      ν.real univ = -log (1-μ.real (Ioi 0)) ∧ (∀ᵐ y ∂ν, y ≤ V) := by
  have := hμ.1
  let F (x : ℝ) := 1 - μ.real (Ioi (max 0 x))
  have hm : Monotone F := fun _ _ hxy => sub_le_sub_left
    (measureReal_mono (Ioi_subset_Ioi (max_le_max le_rfl hxy))) _
  have hpos (x : ℝ) : 0 < F x := sub_pos.mpr
    ((measureReal_mono (Ioi_subset_Ioi (le_max_left 0 x))).trans_lt hp)
  have hc (x : ℝ) : ContinuousWithinAt F (Ici x) x := by
    have hh : Continuous (fun z : ℝ => max 0 z) := continuous_const.max continuous_id
    exact continuousWithinAt_const.sub ((tail_cont μ (max 0 x)).comp hh.continuousWithinAt
      (fun z hz => max_le_max le_rfl hz))
  let L : StieltjesFunction ℝ :=
    ⟨fun x => log (F x),fun x y hxy => log_le_log (hpos x) (hm hxy),
      fun x => (hc x).log (hpos x).ne'⟩
  have hlo : Tendsto L atBot (𝓝 (log (1-μ.real (Ioi 0)))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
    change _ = log (1-μ.real (Ioi (max 0 x)))
    rw [max_eq_left hx]
  have htop (x : ℝ) (hx : V ≤ x) : L x = 0 := by
    have he : Ioi (max 0 x) =ᵐ[μ] (∅ : Set ℝ) := by
      filter_upwards [hu] with y hy
      exact iff_false_intro ((hy.trans (hx.trans (le_max_right _ _))).not_gt)
    change log (1-μ.real (Ioi (max 0 x))) = 0
    rw [measureReal_congr he,measureReal_empty,sub_zero,log_one]
  have hhi : Tendsto L atTop (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop V).mono fun x hx => (htop x hx).symm)
  have hnn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ -log (1-μ.real (Ioi x)) :=
    neg_nonneg.mpr (log_nonpos
      (sub_nonneg.mpr ((measureReal_mono (Ioi_subset_Ioi hx)).trans hp.le))
      (sub_le_self _ measureReal_nonneg))
  refine ⟨L.measure,?_,?_,?_,?_,?_⟩
  · rw [L.measure_univ hlo hhi]
    exact ENNReal.ofReal_lt_top
  · have he : Ioi d =ᵐ[μ] Ioi (0:ℝ) := by
      filter_upwards [hg] with y hy
      exact ⟨fun h => hd.trans_lt h,fun h => hy.resolve_left (ne_of_gt h)⟩
    rw [ae_iff]
    change L.measure {x | ¬d < x} = 0
    simp only [not_lt]
    rw [show {x | x ≤ d} = Iic d from rfl,L.measure_Iic hlo]
    change ENNReal.ofReal (log (1-μ.real (Ioi (max 0 d))) - _) = 0
    rw [max_eq_right hd,measureReal_congr he,sub_self,ENNReal.ofReal_zero]
  · intro x hx
    rw [measureReal_def,L.measure_Ioi hhi,zero_sub]
    change (ENNReal.ofReal (-log (1-μ.real (Ioi (max 0 x))))).toReal = _
    rw [max_eq_right hx,ENNReal.toReal_ofReal (hnn hx)]
  · rw [measureReal_def,L.measure_univ hlo hhi,zero_sub,ENNReal.toReal_ofReal (hnn le_rfl)]
  · rw [ae_iff]
    simp only [not_le]
    change L.measure (Ioi V) = 0
    rw [L.measure_Ioi hhi,htop V le_rfl,sub_self,ENNReal.ofReal_zero]

theorem log_laws_exist {E : Normal} {V : ℝ} (h : E.G.bounded V) (hd : 0 ≤ E.d)
    (hp : ∀ i ∈ E.ordinary.active, E.pᵢ i < 1 ∧ ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d < y) :
    ∃ ν : ℕ → Law, ∀ i ∈ E.ordinary.active,
      ν i univ < ⊤ ∧ (∀ᵐ y ∂ν i, E.d < y) ∧
      (∀ x ≥ (0:ℝ), (ν i).real (Ioi x) = -log (1-(E.G.law i).real (Ioi x))) ∧
      (ν i).real univ = E.kᵢ i ∧ (∀ᵐ y ∂ν i, y ≤ V) := by
  have hx (i : ℕ) (hi : i ∈ E.ordinary.active) :=
    log_measure_exists (h.2.2.1 i hi.1).1 hd (hp i hi).1 (hp i hi).2 (h.2.2.1 i hi.1).2
  choose! ν hν using hx
  exact ⟨ν,hν⟩

end Sharp.Fixed
