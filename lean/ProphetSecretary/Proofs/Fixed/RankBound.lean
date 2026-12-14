module

public import ProphetSecretary.Proofs.Fixed.RankRefund
public import ProphetSecretary.Proofs.Fixed.RankCorrection
public import ProphetSecretary.Proofs.Fixed.RankProphet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.Rank
open Loss
variable {F : Reduction} {φ : Fn} {z t : ℝ}
variable {D : Fn}
attribute [local instance] uniform_prob

theorem step_int (h : F.base) (hc : F.bounded (H F)) (hD : Windows.steps D) :
    Integrable (fun ρ => D (x F ρ)) (ranks F) := by
  obtain ⟨K,hK⟩ := step_bound hD
  exact Integrable.of_bound (hD.2.comp (x_meas h)).aestronglyMeasurable K
    ((x_mem h hc).mono fun _ hx => hK _ hx)

theorem weighted_int (h : F.base) (hc : F.bounded (H F)) :
    Integrable (fun ρ => success ρ * x F ρ) (ranks F) := by
  have hm : Continuous success := by unfold success; fun_prop
  refine Integrable.of_bound (hm.measurable.mul (x_meas h)).aestronglyMeasurable 1 ?_
  filter_upwards [x_mem h hc,ae_restrict_mem measurableSet_Ioc] with ρ hx hρ
  have hs : success ρ ∈ unit := ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hρ.1.le)),
    sub_le_self _ (exp_pos _).le⟩
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le hs)).trans (norm_le hx)

theorem integral_lower_le (h : F.base) (hp : F.linearPlan) (hc : F.bounded (H F))
    (hD : Windows.steps D) :
    (∫ ρ in (0:ℝ)..F.l, lower F.l F.a D ρ) ≤
      F.refund / F.G + cplus * (∫ ρ in (0:ℝ)..F.l, success ρ * x F ρ) -
        ∫ ρ, D (x F ρ) ∂ranks F := by
  have hl := (Gain.l_pos h).le
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mp (lower_int h hD)
  have hc' : Integrable (fun ρ => ∫ a, rebateAt F a ρ ∂timeLaw) (ranks F) :=
    (rebate_int_prod h hp hc).integral_prod_right
  have hw := (weighted_int h hc).const_mul cplus
  rw [intervalIntegral.integral_of_le hl,intervalIntegral.integral_of_le hl,
    refund_eq h hp hc,← integral_const_mul,← integral_add hc' hw,
    ← integral_sub (hc'.fun_add hw) (step_int h hc hD)]
  apply integral_mono_ae hi ((hc'.fun_add hw).sub (step_int h hc hD))
  filter_upwards [x_mem h hc,mark_tail h,ae_restrict_mem measurableSet_Ioc] with ρ hx ht hρ
  have hh := correction_le h hp hρ.1.le hx.1 (by rwa [convert_mark h])
  refine (lower_le F hD hρ.1.le hx).trans ?_
  simp only [entry,Pi.sub_apply,rebate_average h hp hx.1,mul_assoc]
  exact sub_le_sub (add_le_add hh le_rfl) le_rfl

theorem lower_bound (h : F.base) (hp : F.linearPlan) (hc : F.bounded (H F))
    (hD : Windows.steps D) :
    direct F.l F.a D ≤ (F.d + F.G*F.plan.U 1 + F.refund) / F.G -
      (∫ ρ, D (x F ρ) ∂ranks F) - cplus * (F.E.G.P/F.G) := by
  have hd : F.d / F.G = u F.l F.a := by
    rw [h.2.2.2.2.2.2.2.2.2.1,mul_div_cancel_left₀ _ (scale_pos h).ne']
  change (1-cplus)*u F.l F.a + (affine F.l F.a).U 1 - cplus +
    (∫ ρ in (0:ℝ)..F.l, lower F.l F.a D ρ) ≤ _
  rw [add_div,add_div,hd,mul_div_cancel_left₀ _ (scale_pos h).ne',hp.1,prophet h hp hc]
  exact (add_le_add le_rfl (integral_lower_le h hp hc hD)).trans_eq (by ring)

end Sharp.Fixed.Rank
