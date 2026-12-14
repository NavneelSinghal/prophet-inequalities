module

public import ProphetSecretary.FreeOrder
import Mathlib.Tactic.Linarith

/-! Winning probabilities at upper quantiles, free-order.tex lines 222–244. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.FO.Arrival

variable {n : ℕ} {X : Family n} {a : Fin n → ℝ}


theorem prob (hX : Regular X) (i : Fin n) : IsProbabilityMeasure (X i) :=
  (hX.2.1.2.1 i).1

theorem atomless (hX : Regular X) (i : Fin n) : NullSingletonClass (X i) := by
  obtain ⟨f, _, _, he⟩ := hX.2.2 i
  rw [he]
  exact ⟨fun x => withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩

theorem cdf_cont (μ : Law) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    Continuous (fun x => μ.real (Iic x)) := by
  have hc := ((integrable_const (μ := μ) (1 : ℝ)).continuous_primitive 0).add
    (continuous_const (y := μ.real (Iic 0)))
  change Continuous (fun b => (∫ _ in (0:ℝ)..b, (1:ℝ) ∂μ) + μ.real (Iic 0)) at hc
  simpa only [intervalIntegral.integral_const_of_cdf, smul_eq_mul, mul_one, sub_add_cancel] using hc

theorem cdf_lim (μ : Law) [IsProbabilityMeasure μ] :
    Tendsto (fun x => μ.real (Iic x)) atTop (𝓝 1) := by
  have ht := (ENNReal.tendsto_toReal (measure_ne_top μ univ)).comp (tendsto_measure_Iic_atTop μ)
  simpa only [Measure.real, Function.comp_def, measure_univ, ENNReal.toReal_one] using ht

theorem real_le_one {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (s : Set α) : μ.real s ≤ 1 :=
  (measureReal_mono (subset_univ s)).trans_eq probReal_univ

theorem cdf_zero (hX : Regular X) (i : Fin n) : (X i).real (Iic 0) = 0 := by
  obtain ⟨f, _, _, he⟩ := hX.2.2 i
  rw [he, Measure.real, withDensity_absolutelyContinuous _ _ (show
    volume.restrict (Ioi (0 : ℝ)) (Iic 0) = 0 by
      rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi, Ioc_self, measure_empty]),
    ENNReal.toReal_zero]

theorem cdf_strict (hX : Regular X) (i : Fin n) :
    StrictMonoOn (fun x => (X i).real (Iic x)) (Ici 0) := by
  have := prob hX i
  intro x hx y _ hxy
  change (X i).real (Iic x) < (X i).real (Iic y)
  rw [← sub_pos, ← measureReal_sdiff (Iic_subset_Iic.mpr hxy.le) measurableSet_Iic,
    Iic_sdiff_Iic]
  refine lt_of_le_of_ne measureReal_nonneg (Ne.symm ((measureReal_ne_zero_iff).mpr ?_))
  obtain ⟨f, hf, hp, he⟩ := hX.2.2 i
  rw [he, withDensity_apply _ measurableSet_Ioc]
  apply ne_of_gt
  rw [lintegral_pos_iff_support hf.ennreal_ofReal,
    Measure.restrict_apply (measurableSet_support hf.ennreal_ofReal),
    Measure.restrict_apply ((measurableSet_support hf.ennreal_ofReal).inter measurableSet_Ioc)]
  refine lt_of_lt_of_le (show 0 < volume (Ioc x y) by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)) (measure_mono ?_)
  intro z hz
  have hz0 : 0 < z := lt_of_le_of_lt hx hz.1
  exact ⟨⟨(ENNReal.ofReal_pos.mpr (hp z hz0)).ne', hz⟩, hz0⟩

theorem cdf_lt_one (hX : Regular X) (i : Fin n) {x : ℝ} (hx : 0 ≤ x) :
    (X i).real (Iic x) < 1 := by
  have := prob hX i
  exact (cdf_strict hX i hx (show x+1 ∈ Ici (0:ℝ) by exact add_nonneg hx zero_le_one)
    (lt_add_one x)).trans_le (real_le_one _ _)

theorem quantile_cdf (hX : Regular X) (i : Fin n) {x : ℝ} (hx : 0 ≤ x) :
    quantile (X i) ((X i).real (Iic x)) = x := by
  refine IsLeast.csInf_eq ⟨⟨hx, le_rfl⟩, ?_⟩
  intro y hy
  exact le_of_not_gt fun h => (cdf_strict hX i hy.1 hx h).not_ge hy.2

theorem cdf_quantile (hX : Regular X) (i : Fin n) {u : ℝ} (hu : u ∈ Ico 0 1) :
    0 ≤ quantile (X i) u ∧ (X i).real (Iic (quantile (X i) u)) = u := by
  have := prob hX i
  have := atomless hX i
  obtain ⟨b, hb, hub⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((cdf_lim (X i)).eventually (lt_mem_nhds hu.2))).exists
  obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hb (cdf_cont (X i)).continuousOn
    (show u ∈ Icc ((X i).real (Iic 0)) ((X i).real (Iic b)) from
      ⟨by rw [cdf_zero hX i]; exact hu.1, le_of_lt hub⟩)
  rw [quantile_cdf hX i hx.1]
  exact ⟨hx.1, rfl⟩

theorem pi_mem (hX : Regular X) (i : Fin n) (p : ℝ) : πwin X i p ∈ Icc 0 1 := by
  have := prob hX
  unfold πwin
  split
  · exact right_mem_Icc.mpr zero_le_one
  split
  · exact left_mem_Icc.mpr zero_le_one
  exact ⟨Finset.prod_nonneg fun _ _ => measureReal_nonneg,
    Finset.prod_le_one₀ (fun _ _ => measureReal_nonneg) fun _ _ => real_le_one _ _⟩

theorem pi_anti (hX : Regular X) (i : Fin n) : Antitone (πwin X i) := by
  have := prob hX
  intro p q hpq
  by_cases hp : p ≤ 0
  · rw [show πwin X i p = 1 by simp [πwin, hp]]
    exact (pi_mem hX i q).2
  by_cases hq : 1 ≤ q
  · rw [show πwin X i q = 0 by simp [πwin, hq, not_le.mpr (lt_of_lt_of_le zero_lt_one hq)]]
    exact (pi_mem hX i p).1
  have hp' : ¬1 ≤ p := fun h => hq (h.trans hpq)
  have hq' : ¬q ≤ 0 := fun h => hp (hpq.trans h)
  simp only [πwin, hp, hp', hq, hq', ite_false]
  refine Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg) fun j _ =>
    measureReal_mono (Iic_subset_Iic.mpr ?_)
  have h1 := cdf_quantile hX i (u := 1 - q) (by constructor <;> linarith)
  have h2 := cdf_quantile hX i (u := 1 - p) (by constructor <;> linarith)
  apply le_of_not_gt
  intro h
  have hlt : (X i).real (Iic (quantile (X i) (1-p))) <
      (X i).real (Iic (quantile (X i) (1-q))) := cdf_strict hX i h2.1 h1.1 h
  rw [h1.2, h2.2] at hlt
  linarith

theorem pi_at (hX : Regular X) (i : Fin n) {x : ℝ} (hx : 0 ≤ x) :
    πwin X i (1 - (X i).real (Iic x)) =
      ∏ j ∈ Finset.univ.erase i, (X j).real (Iic x) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hX.1
  rw [πwin, ite_eq_right (not_le.mpr (sub_pos.mpr (cdf_lt_one hX i hx)))]
  rcases hx.eq_or_lt with rfl | hx
  · obtain ⟨j, hj⟩ := exists_ne i
    rw [cdf_zero hX i, sub_zero, ite_eq_left le_rfl]
    exact (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
      (cdf_zero hX j)).symm
  have hpos : (X i).real (Iic 0) < (X i).real (Iic x) :=
    cdf_strict hX i le_rfl hx.le hx
  rw [cdf_zero hX i] at hpos
  rw [ite_eq_right (by linarith), sub_sub_cancel, quantile_cdf hX i hx.le]

/-- Every intermediate winning probability occurs at some finite offer value. -/
theorem pi_surj (hX : Regular X) (i : Fin n) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    ∃ p, πwin X i p = u := by
  have := prob hX
  have := atomless hX
  let f := fun x => ∏ j ∈ Finset.univ.erase i, (X j).real (Iic x)
  have hc : Continuous f := continuous_finsetProd _ fun j _ => cdf_cont (X j)
  have ht : Tendsto f atTop (𝓝 1) := by
    simpa only [Finset.prod_const_one] using tendsto_finsetProd (Finset.univ.erase i)
      (fun j _ => cdf_lim (X j))
  obtain ⟨b, hb, hub⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (ht.eventually (lt_mem_nhds hu.2))).exists
  have h0 : f 0 = 0 := by
    rw [show f 0 = _ from (pi_at hX i le_rfl).symm, cdf_zero hX i]
    simp [πwin]
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc hb hc.continuousOn
    (show u ∈ Icc (f 0) (f b) from ⟨h0.le.trans hu.1.le, le_of_lt hub⟩)
  exact ⟨_, (pi_at hX i hx.1).trans he⟩

theorem pi_cont (hX : Regular X) (i : Fin n) : Continuous (πwin X i) := by
  have hm := pi_anti hX i
  refine continuous_iff_continuousAt.mpr fun p => tendsto_order.mpr ⟨?_, ?_⟩
  · intro l hl
    by_cases h : l < 0
    · exact Eventually.of_forall fun x => h.trans_le (pi_mem hX i x).1
    obtain ⟨u, hlu, hup⟩ := exists_between hl
    obtain ⟨q, rfl⟩ := pi_surj hX i (u := u)
      ⟨(le_of_not_gt h).trans_lt hlu, hup.trans_le (pi_mem hX i p).2⟩
    filter_upwards [gt_mem_nhds (show p < q from lt_of_not_ge fun h => hup.not_ge (hm h))]
      with x hx using hlu.trans_le (hm (le_of_lt hx))
  · intro l hl
    by_cases h : 1 < l
    · exact Eventually.of_forall fun x => (pi_mem hX i x).2.trans_lt h
    obtain ⟨u, hpu, hul⟩ := exists_between hl
    obtain ⟨q, rfl⟩ := pi_surj hX i (u := u)
      ⟨(pi_mem hX i p).1.trans_lt hpu, hul.trans_le (le_of_not_gt h)⟩
    filter_upwards [lt_mem_nhds (show q < p from lt_of_not_ge fun h => hpu.not_ge (hm h))]
      with x hx using (hm (le_of_lt hx)).trans_lt hul

end Sharp.FO.Arrival
