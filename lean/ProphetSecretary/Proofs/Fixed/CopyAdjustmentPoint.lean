module

public import ProphetSecretary.Proofs.Fixed.CopyAdjustmentTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.Copy
open Loss

variable {F : Reduction} {i : ℕ} {μ ν : Law}

namespace Adjust

attribute [local instance] uniform_prob

def gap (F : Reduction) (i : ℕ) (z t : ℝ) :=
  F.survive (F.labels \ {i}) z t * ∫ y in Ioi (F.threshold z t),
    ((1-F.qualifies i z t)*F.logTail i y - F.tail i y)

theorem split_survival (h : F.base) (hi : i ∈ F.labels) (z t : ℝ) :
    F.survive F.labels z t = (1-F.qualifies i z t)*F.survive (F.labels \ {i}) z t := by
  let S := (finite_labels h).toFinset
  have he : (S : Set ℕ) = F.labels := (finite_labels h).coe_toFinset
  rw [← he, ← Finset.coe_erase, survive_prod, survive_prod]
  exact (Finset.mul_prod_erase _ _ (show i ∈ S from (finite_labels h).mem_toFinset.mpr hi)).symm

theorem point (h : F.base) (hr : Regular F) (z t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (φ : Fn) :
    payment F z t = cost F φ z t - (∑' i : F.labels, gap F i z t) +
      F.survive F.labels z t * (above F.logTotal (F.threshold z t) -
        (F.G * φ (F.plan.W z t) - 1)) := by
  let := (finite_labels h).fintype
  have hx := (hr.choose_spec.2 z t ht).2
  rw [payment,cost,hazard,total_above h hx,tsum_fintype,tsum_fintype,tsum_fintype,tsum_fintype]
  rw [show ∀ a b c d e : ℝ, a + b*d - c + b*(e-d) = a-c+b*e by intros; ring,
    Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := tails_integrable h i.2 hx
  rw [payment_split h i.2, gap, integral_sub (Integrable.const_mul hi.2.1 _) hi.1,
    integral_const_mul,split_survival h i.2 z t]
  unfold above Reduction.tail
  ring

theorem linear_gap (h : F.base) (hp : F.linearPlan) (x : ℝ) :
    above F.logTotal (F.d + F.G*x) - (F.G*(1-F.l*x)-1) =
      ∫ y, pos (F.d+F.G*x-y) ∂F.logTotal := by
  have := total_finite h
  have hi := total_int h
  have hl : Integrable (fun y => pos (F.d+F.G*x-y)) F.logTotal :=
    ((integrable_const _).sub hi).sup (integrable_const _)
  have he : (∫ y, pos (y-(F.d+F.G*x)) ∂F.logTotal) =
      ((∫ y, y-F.d ∂F.logTotal) - F.l*(F.G*x)) +
      ∫ y, pos (F.d+F.G*x-y) ∂F.logTotal := by
    have hc : F.l*(F.G*x) = ∫ _, F.G*x ∂F.logTotal := by
      rw [integral_const,total_mass h,smul_eq_mul]
    have hm : Integrable (fun y => y-F.d) F.logTotal := hi.sub (integrable_const _)
    rw [hc,← integral_sub hm (integrable_const _),
      ← integral_add (show Integrable (fun y => y-F.d-F.G*x) F.logTotal from
        hm.sub (integrable_const _)) hl]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only [pos]
    cases le_total y (F.d+F.G*x) with
    | inl h => rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]; ring
    | inr h => rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]; ring
  rw [above_eq hi,he]
  linarith only [hp.2]

theorem stream_gap (h : F.base) (hν : F.referenceLaw ν) (x : ℝ) :
    F.G*drift F ν x - 1 = above ν (F.d + F.G*x) := by
  have : IsFiniteMeasure ν := ⟨hν.1⟩
  have hi : Integrable id ν := by
    obtain ⟨B,hB⟩ := hν.2.2.1
    refine Integrable.of_bound measurable_id.aestronglyMeasurable B ?_
    filter_upwards [hB] with y hy
    rw [id_eq,Real.norm_of_nonneg ((d_pos h).le.trans hy.1)]
    exact hy.2
  rw [drift,mul_div_cancel₀ _ (scale_pos h).ne',add_sub_cancel_left,above_eq hi]
  simp only [sub_add_eq_sub_sub]

end Adjust
end Sharp.Fixed.Copy
