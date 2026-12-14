module

public import ProphetSecretary.Proofs.Fixed.CentralData
public import ProphetSecretary.Proofs.Fixed.CopyAdjustment
public import ProphetSecretary.Proofs.Fixed.RankQuantile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The two terms of the raised-stream adjustment, fix.tex:1131–1139.
The tails coincide off the interval from d to d+Gz. At the upper
endpoint the raised tail may jump, so we use the open interval when
substituting the constant raised tail. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Fixed.Central
open Loss Copy.Adjust
attribute [local instance] uniform_prob
variable {F : Reduction} {ν : Law} {z : ℝ}

private theorem R_meas (h : F.base) (hr : Regular F) : Measurable F.R := by
  rw [funext (coeff_R h hr)]
  exact int_meas ((coeff_meas h hr subset_rfl).comp measurable_swap)

private theorem R_bound (h : F.base) (hr : Regular F) (y : ℝ) : ‖F.R y‖ ≤ 1 := by
  rw [coeff_R h hr]
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
    (μ := timeLaw) (.of_forall fun a => coeff_bound h hr subset_rfl a y)

theorem δ_mem (h : F.base) (x : ℝ) : δ F x ∈ Icc 0 F.l := by
  have := Copy.total_finite h
  exact ⟨sub_nonneg.mpr ((measureReal_mono (subset_univ _)).trans_eq (Copy.total_mass h)),
    sub_le_self _ measureReal_nonneg⟩

theorem δ_mono (h : F.base) : Monotone (δ F) := by
  have := Copy.total_finite h
  intro x y hxy
  exact sub_le_sub_left (measureReal_mono (Ioi_subset_Ioi
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy (scale_pos h).le)))) _

private theorem substitute (h : F.base) (hz : 0 < z) {a : ℝ} (ha : a ≤ F.d)
    {f g : ℝ → ℝ} (hout : ∀ y, y ∉ Ioo F.d (F.d+F.G*z) → f y = 0)
    (hin : ∀ x ∈ Ioo (0:ℝ) z, f (F.d+F.G*x) = g x) :
    (∫ y in Ioi a, f y) / F.G = ∫ x in (0:ℝ)..z, g x := by
  have he : (∫ y in Ioi a, f y) = ∫ y in F.d..F.d+F.G*z, f y := by
    rw [intervalIntegral.integral_of_le (le_add_of_nonneg_right (mul_pos (scale_pos h) hz).le),
      integral_Ioc_eq_integral_Ioo,setIntegral_eq_integral_of_forall_compl_eq_zero hout]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
      hout _ (fun hY => hy (ha.trans_lt hY.1))
  have hs : (∫ x in (0:ℝ)..z, f (F.d + F.G*x)) = ∫ x in (0:ℝ)..z, g x := by
    rw [intervalIntegral.integral_of_le hz.le,intervalIntegral.integral_of_le hz.le,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo hin
  rw [he,← hs,intervalIntegral.integral_comp_add_mul f (scale_pos h).ne',mul_zero,add_zero,
    smul_eq_mul,div_eq_inv_mul]

private theorem same_tail (h : F.base) (hm : ν = liftLaw F z)
    (y : ℝ) (hy : y ∉ Ioo F.d (F.d+F.G*z)) :
    F.logTotal.real (Ioi y) = ν.real (Ioi y) := by
  rw [hm,liftLaw,measureReal_def,measureReal_def,Measure.map_apply
    (show Measurable (fun y => max y (F.d+F.G*z)) from measurable_id.max measurable_const) measurableSet_Ioi]
  refine congrArg ENNReal.toReal (measure_congr ?_)
  filter_upwards [Rank.total_gt h] with v hv
  change y < v ↔ y < max v (F.d+F.G*z)
  exact ⟨fun h => h.trans_le (le_max_left _ _),fun h => (lt_max_iff.mp h).elim id
    (fun hl => (le_of_not_gt (fun hd => hy ⟨hd,hl⟩)).trans_lt hv)⟩

private theorem new_tail (h : F.base) (hm : ν = liftLaw F z)
    {x : ℝ} (hx : x < z) : ν.real (Ioi (F.d+F.G*x)) = F.l := by
  rw [← Copy.total_mass h,hm,liftLaw,measureReal_def,Measure.map_apply
    (show Measurable (fun y => max y (F.d+F.G*z)) from measurable_id.max measurable_const) measurableSet_Ioi]
  have he : (fun y => max y (F.d+F.G*z)) ⁻¹' Ioi (F.d+F.G*x) = univ :=
    eq_univ_of_forall fun _ => lt_of_lt_of_le
      (add_lt_add_right (mul_lt_mul_of_pos_left hx (scale_pos h)) _) (le_max_right _ _)
  rw [he]
  rfl

theorem adjustment (h : F.base) (hz : 0 < z) (hν : F.referenceLaw ν) (hm : ν = liftLaw F z) :
    IntervalIntegrable (change F) volume 0 z ∧
      F.adjustment ν / F.G = ∫ x in (0:ℝ)..z, change F x := by
  have hr := regular prices_continuous h (Or.inr ⟨ν,hν⟩)
  let r (x : ℝ) := δ F x * F.R (F.d+F.G*x)
  let p (x : ℝ) := exp (-F.l) * (exp (δ F x)-1)
  have hr' : IntervalIntegrable r volume 0 z := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hz.le]
    refine Integrable.of_bound ((δ_mono h).measurable.mul
      ((R_meas h hr).comp (measurable_const.add (measurable_const.mul measurable_id)))).aestronglyMeasurable
      F.l (.of_forall fun x => ?_)
    rw [norm_mul,Real.norm_of_nonneg (δ_mem h x).1]
    exact (mul_le_of_le_one_right (δ_mem h x).1 (R_bound h hr _)).trans (δ_mem h x).2
  have hp : IntervalIntegrable p volume 0 z :=
    (((Real.exp_monotone.comp (δ_mono h)).intervalIntegrable).sub intervalIntegrable_const).const_mul _
  have he : change F = fun x => C*p x - r x := by
    ext x
    unfold change p r
    rw [mul_assoc]
  have h₁ : (∫ y in Ioi (0:ℝ), F.R y * (F.logTotal.real (Ioi y) - ν.real (Ioi y))) / F.G =
      ∫ x in (0:ℝ)..z, -r x := by
    refine substitute h hz (d_pos h).le (fun y hy => by simp [same_tail h hm y hy]) ?_
    intro x hx
    rw [new_tail h hm hx.2]
    unfold r δ
    ring
  have h₂ : (∫ y in Ioi F.d, exp (-F.logTotal.real (Ioi y)) - exp (-ν.real (Ioi y))) / F.G =
      ∫ x in (0:ℝ)..z, p x := by
    refine substitute h hz le_rfl (fun y hy => by simp [same_tail h hm y hy]) ?_
    intro x hx
    rw [new_tail h hm hx.2]
    unfold p δ
    rw [mul_sub,← exp_add]
    simp
    ring
  rw [he]
  refine ⟨(hp.const_mul _).sub hr',?_⟩
  rw [Reduction.adjustment,add_div,mul_div_assoc,h₁,h₂,intervalIntegral.integral_neg,
    intervalIntegral.integral_sub (hp.const_mul C) hr',intervalIntegral.integral_const_mul C]
  ring

end Sharp.Fixed.Central
