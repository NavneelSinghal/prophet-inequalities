module

public import ProphetSecretary.Proofs.Fixed.RankQuantile
public import ProphetSecretary.Proofs.Fixed.RankInfimum
public import ProphetSecretary.Proofs.Fixed.CopyAdjustment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.Rank
open Loss
variable {F : Reduction} {φ : Fn} {z t : ℝ}
attribute [local instance] uniform_prob
open Copy.Adjust

abbrev ranks (F : Reduction) := volume.restrict (Ioc 0 F.l)

def rebateAt (F : Reduction) (a : Pair) (ρ : ℝ) :=
  live F.plan a * (survive F F.labels a * pos (W F a - x F ρ))

theorem rebate_meas (h : F.base) (hr : Regular F) :
    Measurable (Function.uncurry (rebateAt F)) :=
  ((live_meas F.plan).comp measurable_fst).mul
    (((survive_meas h hr subset_rfl).comp measurable_fst).mul
      ((((W_meas hr).comp measurable_fst).sub ((x_meas h).comp measurable_snd)).max
        measurable_const))

theorem rebate_bound (h : F.base) (hp : F.linearPlan) (hr : Regular F)
    {ρ : ℝ} (hx : 0 ≤ x F ρ) (a : Pair) (ha : a.2 ∈ unit) :
    ‖rebateAt F a ρ‖ ≤ pos (F.plan.U 1) := by
  have hs := affine_shape h hp
  have hu := one_sub_mem ha
  have hb : W F a ≤ F.plan.U 1 := by
    have hh := hs.mono hu (right_mem_Icc.mpr zero_le_one) hu.2
    change W F (a.1,a.2) ≤ _
    rw [W_eq ha,Schedule.W]
    split
    · exact hh
    · exact (hs.order _ hu).trans hh
  rw [rebateAt,norm_mul,norm_mul,Real.norm_of_nonneg
    (show 0 ≤ pos (W F a - x F ρ) from le_max_right _ _)]
  exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (le_max_right _ _))
    (ind_norm _)).trans ((mul_le_of_le_one_left (le_max_right _ _)
      (norm_le (survive_mem h hr subset_rfl _))).trans
        (max_le_max ((sub_le_self _ hx).trans hb) le_rfl))

theorem rebate_int_prod (h : F.base) (hp : F.linearPlan) (hc : F.bounded (H F)) :
    Integrable (Function.uncurry (rebateAt F)) (timeLaw.prod (ranks F)) := by
  have hr := regular prices_continuous h (Or.inl hp)
  refine Integrable.of_bound (rebate_meas h hr).aestronglyMeasurable (pos (F.plan.U 1)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_time,
    Measure.quasiMeasurePreserving_snd.ae (x_mem h hc)] with a ha hx
  exact rebate_bound h hp hr hx.1 _ ha

theorem rebate_average (h : F.base) (hp : F.linearPlan) {ρ : ℝ} (hx : 0 ≤ x F ρ) :
    (∫ a, rebateAt F a ρ ∂timeLaw) =
      F.plan.average (fun z t => F.survive F.labels z t * pos (F.plan.W z t - x F ρ)) := by
  have hr := regular prices_continuous h (Or.inl hp)
  have hi : Integrable (fun a => rebateAt F a ρ) timeLaw := by
    refine Integrable.of_bound ((rebate_meas h hr).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable (pos (F.plan.U 1)) ?_
    exact ae_time.mono (fun a ha => rebate_bound h hp hr hx a ha)
  exact (average_eq hi (fun z t ht => by
    simp only [rebateAt,W_eq ht,survive_eq ht])).symm

theorem convert_mark (h : F.base) (ρ : ℝ) : F.d + F.G*x F ρ = mark F ρ := by
  rw [x,Reduction.normalizeMark,mul_div_cancel₀ _ (scale_pos h).ne',add_sub_cancel]

theorem refund_eq (h : F.base) (hp : F.linearPlan) (hc : F.bounded (H F)) :
    F.refund / F.G = ∫ ρ, ∫ a, rebateAt F a ρ ∂timeLaw ∂ranks F := by
  have hr := regular prices_continuous h (Or.inl hp)
  have hh (z t : ℝ) :
      (∫ y, pos (F.threshold z t - y) ∂F.logTotal) =
      F.G * ∫ ρ, pos (F.plan.W z t - x F ρ) ∂ranks F := by
    rw [← (mark_map h).map_eq,integral_map (mark_meas h).aemeasurable
      (show Measurable (fun y => pos (F.threshold z t - y)) by unfold pos; fun_prop).aestronglyMeasurable,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
    dsimp only
    rw [← convert_mark h ρ,Reduction.threshold,add_sub_add_left_eq_sub,← mul_sub,pos,pos,
      mul_max_of_nonneg _ _ (scale_pos h).le,mul_zero]
  change (F.plan.average (rebate F)) / F.G = _
  rw [avg (rebate_int h hp hr),← integral_div,← integral_integral_swap (rebate_int_prod h hp hc)]
  apply integral_congr_ae
  filter_upwards [ae_time] with ⟨z,t⟩ ht
  simp only [lift,rebate,rebateAt,W_eq ht,survive_eq ht,integral_const_mul,hh]
  have := scale_pos h
  field_simp

end Sharp.Fixed.Rank
