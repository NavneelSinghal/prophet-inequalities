module

public import ProphetSecretary.WindowGrid
public import ProphetSecretary.Proofs.Windows.Single

/-! The kernel deduction in win.tex:906–923. Exchange the order on the
triangle 0 < y < v ≤ Y. Extending the v integral to the full interval
also accounts for the required vanishing of χ above Y. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Windows.Deduct
open Percentile

theorem kernel_bound {a : Test} {g : ℝ} {F G : Fn} {Y : ℝ}
    (hp : a.p.valid g) (hf : ContinuousOn F unit) (hb : a.p.between g F)
    (hz : Single.Positive G 1 Y) (hk : ∀ᵐ v ∂uniform, a.p.χ v ≤ a.kernel G Y v) :
    (∫ y in (0:ℝ)..1, a.p.χ y * (F y - a.p.L y)) ≤
      ∫ y in (0:ℝ)..Y, ((K a.p G 1 Y - a.p.H y)/(ζ G 1 Y y)^2) *
        (∫ v in y..Y, F v - a.p.L v) := by
  let D v := F v - a.p.L v
  let f y := (K a.p G 1 Y - a.p.H y)/(ζ G 1 Y y)^2
  have hd : Integrable D uniform := (hf.sub hp.1.1).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hc : Integrable a.p.χ uniform := by
    refine Integrable.of_bound hp.2.2.2.2.2.1.2.aestronglyMeasurable 1 ?_
    filter_upwards [show ∀ᵐ v ∂uniform, v ∈ Ioc (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioc]
      with v hv
    have hh := (hp.2.2.2.2.2.2.2.2.2.1 v (Ioc_subset_Icc_self hv)).1
    rw [Real.norm_eq_abs,abs_of_nonneg hh.1]
    exact hh.2
  have hi : Integrable (fun v => a.p.χ v * D v) uniform :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hc).mul_continuousOn
        (by rw [uIcc_of_le zero_le_one]; exact hf.sub hp.1.1)))
  have hfc : ContinuousOn f (Icc 0 Y) :=
    (continuousOn_const.sub ((Single.H_cont hp).mono hz.sub)).div (hz.zcont.pow 2)
      (fun y hy => (pow_pos (hz.zpos y hy) 2).ne')
  let T := {z : ℝ × ℝ | z.2 < z.1 ∧ z.1 ≤ Y}
  let L (v y : ℝ) := T.indicator (fun z => D z.1 * f z.2) (v,y)
  have ht : MeasurableSet T := (measurableSet_lt measurable_snd measurable_fst).inter
    (measurableSet_le measurable_fst measurable_const)
  have hj : Integrable (Function.uncurry L) (uniform.prod (volume.restrict (Ioc 0 Y))) :=
    (hd.mul_prod (hfc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).indicator ht
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le hz.hy.1]
  refine (integral_mono_ae hi hj.integral_prod_left ?_).trans_eq
    ((integral_integral_swap hj).trans ?_)
  · filter_upwards [hk,show ∀ᵐ v ∂uniform, v ∈ Ioc (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioc]
      with v hv hx
    refine (mul_le_mul_of_nonneg_right hv
      (show 0 ≤ D v from sub_nonneg.mpr (hb _ (Ioc_subset_Icc_self hx)).2.1)).trans_eq ?_
    change a.kernel G Y v * D v = ∫ y in Ioc 0 Y, L v y
    by_cases h : v ≤ Y
    · have he : L v = (Iio v).indicator (fun y => D v * f y) := by
        ext y
        simp [L,T,h,Set.indicator]
      rw [he,setIntegral_indicator measurableSet_Iio,
        Measure.restrict_congr_set (Filter.EventuallyEqSet.rfl.inter Iio_ae_eq_Iic),
        Ioc_inter_Iic,inf_eq_right.mpr h,integral_const_mul,Test.kernel,ite_eq_left h,
        intervalIntegral.integral_of_le hx.1.le,mul_comm]
    · simp [Test.kernel,L,T,Set.indicator,h]
  · refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    have he : (fun v => L v y) = (Ioc y Y).indicator (fun v => D v * f y) := by
      ext v
      simp [L,T,Set.indicator]
    have hs : Ioc y Y ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc hy.1.le hz.hy.2
    rw [he,uniform,setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr hs,
      integral_mul_const,intervalIntegral.integral_of_le hy.2,mul_comm]

end Sharp.Windows.Deduct
