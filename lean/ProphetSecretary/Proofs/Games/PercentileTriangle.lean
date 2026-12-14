module

public import ProphetSecretary.Proofs.Games.PercentileCovariance

/-! Calibration estimate for the mean time from the inequality on the triangle. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter

namespace Sharp.PS.Percentile
open intervalIntegral (integral_of_le integral_mono_on_of_le_Ioo)

variable {g e : ℝ → ℝ}

private theorem tail_bound (hg : IntervalIntegrable g volume 0 1)
    (h0 : ∀ t ∈ Ioc (0:ℝ) 1, 0 ≤ g t) (h1 : ∀ t ∈ Ioc (0:ℝ) 1, e t ∈ Icc 0 1)
    (hm : ∀ s u : ℝ, 0 < s → 0 < u → s+u ≤ 1 → g (s+u) ≤ e u * g s)
    (u : ℝ) (hu : u ∈ Ioc (0:ℝ) 1) :
    (∫ t in u..1, g t) ≤ e u * (∫ t in (0:ℝ)..1, g t) := by
  have hp := sub_nonneg.mpr hu.2
  have hq := sub_le_self (1:ℝ) hu.1.le
  have ha : IntervalIntegrable g volume u 1 := hg.mono_set (by
    rw [uIcc_of_le hu.2,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hu.1.le le_rfl)
  have hb : IntervalIntegrable g volume 0 (1-u) := hg.mono_set (by
    rw [uIcc_of_le hp,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl hq)
  have hi := ha.comp_add_right u
  rw [sub_self] at hi
  have hs := integral_mono_on_of_le_Ioo hp hi (hb.const_mul (e u))
    (fun s h => hm s u h.1 hu.1 ((lt_sub_iff_add_lt.mp h.2).le))
  rw [intervalIntegral.integral_comp_add_right,zero_add,sub_add_cancel,
    intervalIntegral.integral_const_mul] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval
    le_rfl hp hq ((ae_restrict_mem measurableSet_Ioc).mono h0) hg) (h1 u hu).1)

private theorem triangle_integral (hg : IntervalIntegrable g volume 0 1)
    (he : IntervalIntegrable e volume 0 1)
    (h0 : ∀ t ∈ Ioc (0:ℝ) 1, 0 ≤ g t) (h1 : ∀ t ∈ Ioc (0:ℝ) 1, e t ∈ Icc 0 1)
    (hm : ∀ s u : ℝ, 0 < s → 0 < u → s+u ≤ 1 → g (s+u) ≤ e u * g s) :
    (∫ t in (0:ℝ)..1, (t-t^2/2) * g t) ≤
      (∫ t in (0:ℝ)..1, (1-t) * e t) * (∫ t in (0:ℝ)..1, g t) := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let k := fun u t : ℝ => if u < t then (1-u) * g t else 0
  have hμ : ∀ᵐ t ∂μ, t ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hi : Integrable (fun u : ℝ => 1-u) μ :=
    ((continuous_const.sub continuous_id').intervalIntegrable 0 1).1
  have hk : Integrable (Function.uncurry k) (μ.prod μ) := by
    have hh := (hi.mul_prod (show Integrable g μ from hg.1)).indicator
      (measurableSet_lt measurable_fst measurable_snd)
    refine hh.congr ?_
    filter_upwards with p
    simp [indicator,k,Function.uncurry]
  have ht (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      (∫ u, k u t ∂μ) = (t-t^2/2) * g t := by
    have hset : Iio t ∩ Ioc (0:ℝ) 1 = Ioo 0 t := by
      ext u
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.le.trans ht.2⟩⟩
    change (∫ u, (Iio t).indicator (fun u => (1-u) * g t) u ∂μ) = _
    rw [integral_indicator measurableSet_Iio]
    unfold μ
    rw [Measure.restrict_restrict measurableSet_Iio,hset,← integral_Ioc_eq_integral_Ioo,
      ← integral_of_le ht.1.le,intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub intervalIntegrable_const
        (continuous_id'.intervalIntegrable _ _),intervalIntegral.integral_const,integral_id]
    simp
  have hu (u : ℝ) (hu : u ∈ Ioc (0:ℝ) 1) :
      (∫ t, k u t ∂μ) ≤ (1-u) * e u * (∫ t in (0:ℝ)..1, g t) := by
    change (∫ t, (Ioi u).indicator (fun t => (1-u) * g t) t ∂μ) ≤ _
    rw [integral_indicator measurableSet_Ioi]
    unfold μ
    rw [Measure.restrict_restrict measurableSet_Ioi,inter_comm,Ioc_inter_Ioi,max_eq_right hu.1.le,
      ← integral_of_le hu.2,intervalIntegral.integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (tail_bound hg h0 h1 hm u hu) (sub_nonneg.mpr hu.2)
  have hw : IntervalIntegrable (fun u => (1-u) * e u) volume 0 1 :=
    he.continuousOn_mul (continuous_const.sub continuous_id').continuousOn
  rw [← intervalIntegral.integral_mul_const,integral_of_le zero_le_one,
    integral_of_le zero_le_one]
  rw [← integral_congr_ae (hμ.mono ht),← integral_integral_swap hk]
  exact integral_mono_ae hk.integral_prod_left (hw.mul_const _).1 (hμ.mono hu)

private theorem moment_bound (hg : IntervalIntegrable g volume 0 1)
    (h0 : ∀ t ∈ Ioc (0:ℝ) 1, 0 ≤ g t) (h1 : ∀ t ∈ Ioc (0:ℝ) 1, e t ∈ Icc 0 1)
    (hm : ∀ s u : ℝ, 0 < s → 0 < u → s+u ≤ 1 → g (s+u) ≤ e u * g s) :
    2 * (∫ t in (0:ℝ)..1, t * g t) ≤ 3 * ∫ t in (0:ℝ)..1, (t-t^2/2) * g t := by
  have ht : ContinuousOn (fun s : ℝ => s) (uIcc 0 1) := continuousOn_id
  have hi := hg.continuousOn_mul ht
  have hh : ∀ u s : ℝ, 0 < u → u < s → s ≤ 1 → s * g s * u ≤ u * g u * s := by
    intro u s hu hus hs
    have hu' := hu.le.trans hus.le
    have ha := hm u (s-u) hu (sub_pos.mpr hus) (by linarith)
    rw [add_sub_cancel] at ha
    have he := (h1 (s-u) ⟨sub_pos.mpr hus,(sub_le_self _ hu.le).trans hs⟩).2
    have hb := ha.trans (mul_le_of_le_one_left (h0 u ⟨hu,hus.le.trans hs⟩) he)
    linarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg hu.le hu')]
  have hcov := covariance (continuous_id'.intervalIntegrable _ _) hi hh
  have heq : (∫ s in (0:ℝ)..1, s * s) = 1/3 := by
    simp_rw [← sq, integral_pow]
    norm_num
  rw [heq,integral_id] at hcov
  have heq' : (∫ s in (0:ℝ)..1, (s-s^2/2) * g s) =
      (∫ s in (0:ℝ)..1, s * g s) - (∫ s in (0:ℝ)..1, s * (s * g s)) / 2 := by
    rw [← intervalIntegral.integral_div,← intervalIntegral.integral_sub hi
      ((hi.continuousOn_mul ht).div_const 2)]
    exact intervalIntegral.integral_congr (fun _ _ => by ring)
  rw [heq']
  linarith only [hcov]

theorem triangle (hg : IntervalIntegrable g volume 0 1) (he : IntervalIntegrable e volume 0 1)
    (h0 : ∀ t ∈ Ioc (0:ℝ) 1, 0 ≤ g t) (h1 : ∀ t ∈ Ioc (0:ℝ) 1, e t ∈ Icc 0 1)
    (hm : ∀ s u : ℝ, 0 < s → 0 < u → s+u ≤ 1 → g (s+u) ≤ e u * g s) :
    2 * ((∫ t in (0:ℝ)..1, t * g t) / (∫ t in (0:ℝ)..1, g t)) ≤
      3 * ∫ t in (0:ℝ)..1, (1-t) * e t := by
  have hge : 0 ≤ ∫ t in (0:ℝ)..1, g t := by
    rw [integral_of_le zero_le_one]
    exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioc).mono h0)
  rcases hge.eq_or_lt with hz|hp
  · rw [← hz,div_zero,mul_zero,integral_of_le zero_le_one]
    refine mul_nonneg (by norm_num) (integral_nonneg_of_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (sub_nonneg.mpr ht.2) (h1 t ht).1
  rw [← mul_div_assoc,div_le_iff₀ hp,mul_assoc]
  exact (moment_bound hg h0 h1 hm).trans
    (mul_le_mul_of_nonneg_left (triangle_integral hg he h0 h1 hm) (by norm_num))

end Sharp.PS.Percentile
