module

public import ProphetSecretary.Proofs.Games.MomentVarianceData
public import ProphetSecretary.Proofs.Games.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Sharp.Cloud Topology
namespace Sharp.PS.Moment
open Game
variable {G : Game} {E : Normal} {B h u v : ℝ} {μ : Law}

/-! Two draws from the same law contribute the variance when we
keep the squared difference only in the order where it is positive.
This applies both at each label and to independent game maxima. -/

theorem pair_square {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hm : Measurable f) {K : ℝ} (hb : ∀ᵐ x ∂μ, |f x| ≤ K) :
    (∫ x, ∫ y, pos (f x - f y)^2 ∂μ ∂μ) = (∫ x, (f x)^2 ∂μ) - (∫ x, f x ∂μ)^2 := by
  let d (p : α × α) := pos (f p.1 - f p.2)^2
  have hd : Integrable d (μ.prod μ) := by
    have hh : Measurable d := by unfold d pos; fun_prop
    refine Integrable.of_bound hh.aestronglyMeasurable ((K+K)^2) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb,
      Measure.quasiMeasurePreserving_snd.ae hb] with p ha hb'
    have hK := (abs_nonneg _).trans ha
    unfold d
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_max_right _ _)
      (max_le ((le_abs_self _).trans ((abs_sub _ _).trans (add_le_add ha hb')))
        (add_nonneg hK hK)) 2
  have hd' : Integrable (d ∘ Prod.swap) (μ.prod μ) :=
    Measure.measurePreserving_swap.integrable_comp_of_integrable hd
  have he : (∫ z, (d ∘ Prod.swap) z ∂μ.prod μ) = ∫ z, d z ∂μ.prod μ :=
    integral_pull Measure.measurePreserving_swap (by unfold d pos; fun_prop)
  have hi : Integrable f μ := Integrable.of_bound hm.aestronglyMeasurable K
    (by simpa only [Real.norm_eq_abs])
  have hi2 : Integrable (fun x => f x ^ 2) μ := by
    refine Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (K^2) ?_
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx _
  have hx := hi2.comp_fst μ
  have hy := hi2.comp_snd μ
  have hxy := (hi.mul_prod hi).const_mul 2
  have hs : (∫ z, d z + (d ∘ Prod.swap) z ∂μ.prod μ) =
      ∫ z, (f z.1)^2 + (f z.2)^2 - 2*(f z.1 * f z.2) ∂μ.prod μ := by
    apply integral_congr_ae
    refine .of_forall fun z => ?_
    simp only [d,Function.comp_apply,Prod.fst_swap,Prod.snd_swap,pos]
    rcases le_total (f z.1) (f z.2) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]; ring
  have hadd := hx.add hy
  simp only [Pi.add_def] at hadd
  rw [integral_add hd hd',he,integral_sub hadd hxy,integral_add hx hy,
    integral_const_mul,integral_prod_mul] at hs
  rw [integral_prod _ hx,integral_prod_symm _ hy] at hs
  simp only [integral_const,probReal_univ,one_smul] at hs
  change (∫ x, ∫ y, d (x,y) ∂μ ∂μ) = _
  rw [← integral_prod _ hd]
  linarith only [hs]

end Sharp.PS.Moment
