module

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import ProphetSecretary.Proofs.Windows.BaselineReciprocal
public import ProphetSecretary.Proofs.Windows.GridBounded
public import ProphetSecretary.Proofs.Windows.VariationLower
public import ProphetSecretary.Proofs.Windows.VariationCost

/-! The baseline time estimate in win:contrib. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology BigOperators

namespace Sharp.Windows
open Profile Length Percentile

open Variation

variable {n : ℕ} {A : System n} {a : Test}

private lemma x_cut (ha : A.base) (i : Fin n) {x y : ℝ} (hx : x ∈ unit) (hy : y ∈ unit) :
    A.x i y < x ↔ y < prim (single A i) x := by
  have hz := (single_slope ha i (show (1:ℝ) ∈ unit from ⟨zero_le_one,le_rfl⟩)).maps hx
  have htime : A.time y < A.time (prim (single A i) x) ↔ y < prim (single A i) x := by
    rw [← (clock_strict ha).lt_iff_lt (time_nonneg ha hy) (time_nonneg ha hz),
      (time_spec ha hy).2, (time_spec ha hz).2, mul_lt_mul_iff_right₀ ha.2.2.1.1]
  rw [← htime, single_time ha i hx,
    ← ((regular ha).strict i).lt_iff_lt (time_nonneg ha hy) (len_ge ha i hx)]
  unfold primitive System.x
  rw [(ha.2.2.2.1 i).2.2.2.2 _ hx, div_lt_iff₀ ha.2.2.1.1, mul_comm A.g]

private lemma excess_eq (ha : A.base) (i : Fin n) {y : ℝ} (hy : y ∈ unit) :
    excess A y i = ∫ x, if y < Grid.ext (prim (single A i)) x then A.ρ i x else 0 ∂uniform := by
  let z := min 1 (A.x i y)
  have hz : z ∈ unit :=
    ⟨le_min zero_le_one (hy.1.trans (x_lower ha i hy)), min_le_left _ _⟩
  have he : excess A y i = ∫ v in z..1, A.ρ i v := by
    have hh := tail_integral (Key.meas_score A ha.2.1 i) (continuous_const (y := (1:ℝ))) hz.2
    simp only [one_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hh
    change _ = ∫ v in z..1, tail (A.Q i) v
    rw [hh]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have hu := (Key.score_unit A ha.2.1 i u).2
    simp only [min_eq_right hu, pos]
    unfold z
    rcases le_total (A.x i y) 1 with h|h
    · rw [min_eq_right h]
      rcases le_total (A.Q i u) (A.x i y) with l|l
      · rw [max_eq_left l, sub_self, max_eq_right (sub_nonpos.mpr l)]
      · rw [max_eq_right l, max_eq_left (sub_nonneg.mpr l)]
    · rw [min_eq_left h, max_eq_left hu, max_eq_right (sub_nonpos.mpr (hu.trans h)), sub_self]
  trans ∫ x, (Ioi z).indicator (A.ρ i) x ∂uniform
  · rw [he, integral_indicator measurableSet_Ioi, uniform, Measure.restrict_restrict measurableSet_Ioi,
      inter_comm, Ioc_inter_Ioi, max_eq_right hz.1, intervalIntegral.integral_of_le hz.2]
  apply integral_congr_ae
  rw [uniform]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hxu : x ∈ unit := Ioc_subset_Icc_self hx
  simp only [indicator, mem_Ioi, Grid.ext_eq hxu, z, min_lt_iff, not_lt.mpr hx.2, false_or,
    x_cut ha i hxu hy]

private lemma baseline_contrib (ha : A.base) (hav : a.valid) (i : Fin n) :
    IntervalIntegrable (fun y => a.p.W y * excess A y i) volume 0 1 ∧
    (∫ y in (0:ℝ)..1, a.p.W y * excess A y i) =
      ∫ x in (0:ℝ)..1, A.ρ i x * a.p.H (prim (single A i) x) := by
  let D := Grid.ext (prim (single A i))
  let k (y x : ℝ) := if y < D x then a.p.W y * A.ρ i x else 0
  have hs := single_slope ha i (show (1:ℝ) ∈ unit from ⟨zero_le_one,le_rfl⟩)
  have hD : Continuous D := Grid.ext_cont hs.cont
  have hw : Integrable a.p.W uniform := (W_int hav.2.2.2.1).1
  have hr : Integrable (A.ρ i) uniform := ((tail_anti (A.Q i)).intervalIntegrable
    (μ := volume) (a := 0) (b := 1)).1
  have hk : Integrable (Function.uncurry k) (uniform.prod uniform) :=
    (hw.mul_prod hr).indicator (measurableSet_lt measurable_fst (hD.measurable.comp measurable_snd))
  have he : (fun y => ∫ x, k y x ∂uniform) =ᵐ[uniform] fun y => a.p.W y * excess A y i := by
    change _ =ᵐ[volume.restrict (Ioc (0:ℝ) 1)] _
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [excess_eq ha i (Ioc_subset_Icc_self hy), ← integral_const_mul]
    simp only [k, D, mul_ite, mul_zero]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  refine ⟨hk.integral_prod_left.congr he, (integral_congr_ae he.symm).trans
    ((integral_integral_swap hk).trans ?_)⟩
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hx' : x ∈ unit := Ioc_subset_Icc_self hx
  have hd := hs.maps hx'
  rw [mul_comm (A.ρ i x), Weights.H, ← intervalIntegral.integral_mul_const]
  have hdx : D x = prim (single A i) x := Grid.ext_eq hx' _
  change (∫ y, (Iio (D x)).indicator (fun y => a.p.W y * A.ρ i x) y ∂uniform) = _
  rw [integral_indicator measurableSet_Iio, setIntegral_congr_set Iio_ae_eq_Iic, uniform,
    Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioc_inter_Iic,
    hdx, inf_eq_right.mpr hd.2, intervalIntegral.integral_of_le hd.1]

private lemma baseline_point (ha : A.base) (hav : a.valid) (hg : a.g = A.g)
    (hb : a.p.between a.g A.F) {y : ℝ} (hy : y ∈ unit) :
    A.F y ≤ a.p.U y + a.p.W y * (1/a.p.U y - 1/a.g + (1-y+y*log y))
      - a.p.χ y * (a.p.U y - a.p.L y) + a.p.χ y * (A.F y - a.p.L y)
      - a.p.W y * (1-y+y*log y) + ∑ i, a.p.W y * excess A y i := by
  obtain ⟨hl,hlf,hfu⟩ := hb y hy
  have hf := (hav.2.2.1.1.trans_le hl).trans_le hlf
  have hu := hf.trans_le hfu
  obtain ⟨hχ,hw,_⟩ := hav.2.2.2.1.2.2.2.2.2.2.2.2.2.1 y hy
  have hle : a.p.W y ≤ (1-a.p.χ y) * A.F y * a.p.U y :=
    hw.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlf (sub_nonneg.mpr hχ.2)) hu.le)
  have he : a.p.W y * (1/A.F y - 1/a.p.U y) ≤ (1-a.p.χ y) * (a.p.U y - A.F y) := by
    have hh := mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hfu)
    field_simp
    linarith only [hh]
  have hsum : ∑ i, excess A y i = 1/a.g - 1/A.F y := by
    rw [hg, reciprocal ha hy, sub_sub_cancel]
    rfl
  rw [← Finset.mul_sum, hsum]
  linarith only [he]

theorem baseline (ha : A.base) (hav : a.valid) (hg : a.g = A.g)
    (hb : a.p.between a.g A.F) :
    A.time 1 ≤ a.baseCost + (∫ y in (0:ℝ)..1, a.p.χ y * (A.F y - a.p.L y))
      - (∫ y in (0:ℝ)..1, a.p.W y * (1-y+y*log y))
      + ∑ i, ∫ x in (0:ℝ)..1, A.ρ i x * a.p.H (prim (single A i) x) := by
  have hp := hav.2.2.2.1
  have hχ : Grid.Reg a.p.χ := by
    refine ⟨hp.2.2.2.2.2.1.2.aemeasurable,1,fun x hx => ?_⟩
    have hh := (hp.2.2.2.2.2.2.2.2.2.1 x hx).1
    rw [abs_of_nonneg hh.1]
    exact hh.2
  have hD : Continuous (fun y : ℝ => 1-y+y*log y) :=
    (continuous_const.sub continuous_id').add continuous_mul_log
  have hu : ∀ x ∈ unit, 0 < a.p.U x := fun x hx =>
    ((hav.2.2.1.1.trans_le (hb x hx).1).trans_le (hb x hx).2.1).trans_le (hb x hx).2.2
  have hC : IntervalIntegrable (fun y => a.p.U y + a.p.W y *
      (1/a.p.U y - 1/a.g + (1-y+y*log y)) - a.p.χ y*(a.p.U y-a.p.L y)) volume 0 1 :=
    ((Grid.Reg.of_cont hp.2.1.1).int.add
      ((W_int hp).mul_continuousOn (by
        rw [uIcc_of_le zero_le_one]
        exact ((continuousOn_const.div hp.2.1.1 (fun x hx => (hu x hx).ne')).sub
          continuousOn_const).add hD.continuousOn))).sub
      (hχ.mul (Grid.Reg.of_cont (hp.2.1.1.sub hp.1.1))).int
  have hL := (hχ.mul (Grid.Reg.of_cont ((F_cont ha).sub hp.1.1))).int
  have hW := (W_int hp).mul_continuousOn (hD.continuousOn (s := uIcc 0 1))
  have hs : IntervalIntegrable (fun y => ∑ i, a.p.W y * excess A y i) volume 0 1 := by
    convert IntervalIntegrable.sum Finset.univ
      (f := fun i y => a.p.W y * excess A y i) (fun i _ => (baseline_contrib ha hav i).1) using 1
    ext y
    rw [Finset.sum_apply]
  have ht := intervalIntegral.integral_mono_on zero_le_one (Grid.Reg.of_cont (F_cont ha)).int
    (((hC.add hL).sub hW).add hs) (fun _ hy => baseline_point ha hav hg hb hy)
  rw [intervalIntegral.integral_add ((hC.add hL).sub hW) hs,
    intervalIntegral.integral_sub (hC.add hL) hW, intervalIntegral.integral_add hC hL,
    intervalIntegral.integral_finsetSum (f := fun i y => a.p.W y * excess A y i)
      (fun i _ => (baseline_contrib ha hav i).1),
    time_integral ha le_rfl zero_le_one le_rfl, time_zero ha, sub_zero] at ht
  simp_rw [fun i => (baseline_contrib ha hav i).2] at ht
  exact ht

end Sharp.Windows
