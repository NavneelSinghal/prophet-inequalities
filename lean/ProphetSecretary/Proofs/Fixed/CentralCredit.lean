module

public import ProphetSecretary.Proofs.Fixed.CentralAdjustment
public import ProphetSecretary.Proofs.Fixed.LossRanks
import Mathlib.Tactic.Ring

/-! Distribute the linear part of the adjustment among the labels,
fix.tex:1161–1167. The log draw of each label contributes on the
part of the interval above that draw. Using a closed comparison in
the draw variable includes the mass of atoms in δ. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Fixed.Central
open Loss
variable {F : Reduction} {z : ℝ} {j : ℕ}

private theorem cumulative (h : F.base) [Fintype F.labels] {x : ℝ} (hx : 0 ≤ x) :
    δ F x = ∑ i : F.labels, F.E.kᵢ i * (F.logDraw i).real (Iic x) := by
  have ht := add_nonneg (d_pos h).le (mul_nonneg (scale_pos h).le hx)
  rw [δ,← Copy.total_mass h,Copy.total_real h,Copy.total_tail h ht,tsum_fintype,
    tsum_fintype,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := logDraw_prob h i.property
  have he := logDraw_tail h i.property ht
  rw [Reduction.normalizeMark,add_sub_cancel_left,mul_div_cancel_left₀ _ (scale_pos h).ne'] at he
  rw [log_mass h i.property,← compl_Ioi,probReal_compl_eq_one_sub measurableSet_Ioi,he,
    mul_sub,mul_one,mul_div_cancel₀ _ (rate_pos h i.property).ne']

private theorem per_label (h : F.base) (hz : 0 < z)
    (hi : IntervalIntegrable (C₁ F.l F.a) volume 0 z) (hj : j ∈ F.labels) :
    Integrable (credit F.l F.a z) (F.logDraw j) ∧
    IntervalIntegrable (fun x => C₁ F.l F.a x * (F.logDraw j).real (Iic x)) volume 0 z ∧
    (∫ x in (0:ℝ)..z, C₁ F.l F.a x * (F.logDraw j).real (Iic x)) =
      ∫ y, credit F.l F.a z y ∂F.logDraw j := by
  let S := {p : ℝ × ℝ | p.2 ≤ p.1}
  let f (x y : ℝ) := S.indicator (fun p => C₁ F.l F.a p.1) (x,y)
  have := logDraw_prob h hj
  have hc : Integrable (C₁ F.l F.a) (volume.restrict (Ioc 0 z)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hz.le).mp hi
  have hf : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc 0 z)).prod (F.logDraw j)) :=
    (hc.comp_fst _).indicator (measurableSet_le measurable_snd measurable_fst)
  have hx (x : ℝ) : (∫ y, f x y ∂F.logDraw j) = C₁ F.l F.a x * (F.logDraw j).real (Iic x) := by
    have he : f x = (Iic x).indicator (fun _ => C₁ F.l F.a x) := by
      ext y
      simp [S,f,Set.indicator]
    rw [he,integral_indicator measurableSet_Iic,setIntegral_const,smul_eq_mul,mul_comm]
  have hy : (fun y => ∫ x in Ioc 0 z, f x y) =ᵐ[F.logDraw j] credit F.l F.a z := by
    filter_upwards [logDraw_pos h hj] with y hy
    have he : (fun x => f x y) = (Ici y).indicator (C₁ F.l F.a) := by
      ext x
      simp [S,f,Set.indicator]
    rw [he,setIntegral_indicator measurableSet_Ici,
      Measure.restrict_congr_set (Filter.EventuallyEqSet.rfl.inter Ioi_ae_eq_Ici.symm),
      Ioc_inter_Ioi,max_eq_right hy.le,credit]
    rcases le_total y z with hl|hl
    · rw [min_eq_left hl,intervalIntegral.integral_of_le hl]
    · simp [min_eq_right hl,Ioc_eq_empty_of_le hl]
  refine ⟨hf.integral_prod_right.congr hy,
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hz.le).mpr
      (hf.integral_prod_left.congr (.of_forall hx)),?_⟩
  rw [intervalIntegral.integral_of_le hz.le]
  exact (integral_congr_ae (.of_forall hx)).symm.trans
    ((integral_integral_swap hf).trans (integral_congr_ae hy))

theorem credit_int (h : F.base) (hz : 0 < z)
    (hi : IntervalIntegrable (C₁ F.l F.a) volume 0 z) (hj : j ∈ F.labels) :
    Integrable (credit F.l F.a z) (F.logDraw j) := (per_label h hz hi hj).1

theorem credit_integral (h : F.base) (hz : 0 < z)
    (hi : IntervalIntegrable (C₁ F.l F.a) volume 0 z) :
    IntervalIntegrable (fun x => C₁ F.l F.a x * δ F x) volume 0 z ∧
    (∫ x in (0:ℝ)..z, C₁ F.l F.a x * δ F x) =
      ∑' i : F.labels, F.E.kᵢ i * ∫ y, credit F.l F.a z y ∂F.logDraw i := by
  have hf : F.labels.Finite := h.2.2.1.subset fun _ hi => hi.1
  let := hf.fintype
  let f (i : F.labels) (x : ℝ) := F.E.kᵢ i * (C₁ F.l F.a x * (F.logDraw i).real (Iic x))
  have hs (i : F.labels) (_ : i ∈ Finset.univ) : IntervalIntegrable (f i) volume 0 z :=
    (per_label h hz hi i.property).2.1.const_mul _
  have he : EqOn (∑ i, f i) (fun x => C₁ F.l F.a x * δ F x) (uIoc 0 z) := by
    rw [uIoc_of_le hz.le]
    intro x hx
    dsimp only
    rw [cumulative h hx.1.le,Finset.mul_sum,Finset.sum_apply]
    exact Finset.sum_congr rfl (fun i _ => by unfold f; ring)
  refine ⟨(IntervalIntegrable.sum _ hs).congr he,?_⟩
  rw [← intervalIntegral.integral_congr_ae (f := ∑ i, f i) (.of_forall fun _ hx => he hx),tsum_fintype]
  simp only [Finset.sum_apply,intervalIntegral.integral_finsetSum hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold f
  rw [intervalIntegral.integral_const_mul,(per_label h hz hi i.property).2.2]

end Sharp.Fixed.Central
