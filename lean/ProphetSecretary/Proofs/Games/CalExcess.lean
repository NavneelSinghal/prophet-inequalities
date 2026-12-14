module

public import ProphetSecretary.Proofs.Games.ProphetLabel
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! One-sided derivatives of the expected gain over the best rival. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology Sharp.Cloud

namespace Sharp.PS.Cal
open Game

variable {G : Game} {B : ℝ}

private theorem rival_meas (G : Game) (j : ℕ) : Measurable (G.rivals j) := by
  cases j with
  | zero =>
    rw [show G.rivals 0 = G.M by funext w; simp [rivals,M]]
    exact G.measurable_M
  | succ i => exact Prophet.rivals_meas G i

private theorem rival_nonneg (G : Game) (j : ℕ) (w : Sample) : 0 ≤ G.rivals j w := by
  cases j with
  | zero => simpa [rivals,M] using G.M_nonneg w
  | succ i => exact Prophet.rivals_nonneg G i w

theorem excess_zero (G : Game) (j : ℕ) : G.excess j 0 = 0 := by
  simp [excess,pos,max_eq_right (neg_nonpos.mpr (rival_nonneg G j _))]

private theorem excess_slope (h : G.bounded B) (j : ℕ) (x : ℝ)
    {l : Filter ℝ} [l.IsCountablyGenerated] {p : Sample → Prop}
    (hp : MeasurableSet {w | p w})
    (hl : ∀ w, ∀ᶠ y in l,
      (pos (y-G.rivals j w) - pos (x-G.rivals j w)) / (y-x) = ind (p w)) :
    Tendsto (slope (G.excess j) x) l (𝓝 (prob G.sample p)) := by
  have := sample_prob h
  have hi (y : ℝ) : Integrable (fun w => pos (y-G.rivals j w)) G.sample := by
    have hm : Measurable (fun w => pos (y-G.rivals j w)) :=
      (measurable_const.sub (rival_meas G j)).max measurable_const
    refine Integrable.of_bound hm.aestronglyMeasurable (pos y) (.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ pos (y-G.rivals j w) from le_max_right _ _)]
    exact max_le_max (sub_le_self _ (rival_nonneg G j w)) le_rfl
  have he : (∫ w, ind (p w) ∂G.sample) = prob G.sample p := by
    simpa [prob,ind,indicator] using integral_indicator_one (μ := G.sample) hp
  let D (y : ℝ) (w : Sample) := (pos (y-G.rivals j w) - pos (x-G.rivals j w)) / (y-x)
  rw [← he]
  refine (tendsto_integral_filter_of_dominated_convergence (F := D) (fun _ => 1)
    (.of_forall fun y => (((hi y).sub (hi x)).div_const _).aestronglyMeasurable)
    ?_ (integrable_const _) (.of_forall fun w => tendsto_const_nhds.congr' ((hl w).mono fun _ hy => hy.symm))).congr' ?_
  · filter_upwards with y
    filter_upwards with w
    by_cases hxy : y = x
    · simp [D,hxy]
    unfold D
    rw [Real.norm_eq_abs,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy)),one_mul]
    simpa only [pos,sub_sub_sub_cancel_right] using
      abs_max_sub_max_le_abs (y-G.rivals j w) (x-G.rivals j w) 0
  · filter_upwards with y
    simp only [D,slope_def_field,excess,integral_div,integral_sub (hi y) (hi x)]

/-- A tie with the best rival contributes one to the right slope and
zero to the left slope. Both difference quotients are bounded by one. -/
theorem excess_deriv (h : G.bounded B) (j : ℕ) (x : ℝ) :
    HasDerivWithinAt (G.excess j) (prob G.sample (fun w => G.rivals j w < x)) (Iic x) x ∧
    HasDerivWithinAt (G.excess j) (prob G.sample (fun w => G.rivals j w ≤ x)) (Ici x) x := by
  rw [hasDerivWithinAt_iff_tendsto_slope,Iic_sdiff_right,
    hasDerivWithinAt_iff_tendsto_slope,Ici_sdiff_left]
  constructor
  · refine excess_slope h j x (measurableSet_lt (rival_meas G j) measurable_const) fun w => ?_
    by_cases hw : G.rivals j w < x
    · filter_upwards [Ioo_mem_nhdsLT hw] with y hy
      simp only [ind,hw,ite_true,pos,max_eq_left (sub_nonneg.mpr hy.1.le),
        max_eq_left (sub_nonneg.mpr hw.le),sub_sub_sub_cancel_right,
        div_self (sub_ne_zero.mpr hy.2.ne)]
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hh := le_of_not_gt hw
      simp [ind,hw,pos,max_eq_right (sub_nonpos.mpr hh),
        max_eq_right (sub_nonpos.mpr ((le_of_lt hy).trans hh))]
  · refine excess_slope h j x (measurableSet_le (rival_meas G j) measurable_const) fun w => ?_
    by_cases hw : G.rivals j w ≤ x
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : x < y := hy
      simp only [ind,hw,ite_true,pos,max_eq_left (sub_nonneg.mpr (hw.trans hy'.le)),
        max_eq_left (sub_nonneg.mpr hw),sub_sub_sub_cancel_right,
        div_self (sub_ne_zero.mpr hy'.ne')]
    · have hh := lt_of_not_ge hw
      filter_upwards [Ioo_mem_nhdsGT hh] with y hy
      simp [ind,hw,pos,max_eq_right (sub_nonpos.mpr hh.le),
        max_eq_right (sub_nonpos.mpr hy.2.le)]

theorem excess_continuous (h : G.bounded B) (j : ℕ) : Continuous (G.excess j) := by
  refine continuous_iff_continuousAt.mpr fun x => continuousAt_iff_continuous_left_right.mpr ?_
  obtain ⟨hl,hr⟩ := excess_deriv h j x
  exact ⟨hl.continuousWithinAt,hr.continuousWithinAt⟩

end Sharp.PS.Cal
