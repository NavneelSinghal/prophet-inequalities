module

public import ProphetSecretary.Proofs.Fixed.CopyHazard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.Copy
open Loss
variable {F : Reduction} {φ : Fn} {z t : ℝ}

attribute [local instance] uniform_prob

theorem payment_int (h : F.base) (hr : Regular F) :
    Integrable (fun a : Pair => live F.plan a * payment F a.1 a.2) timeLaw := by
  let := (finite_labels h).fintype
  simp only [payment,tsum_fintype,Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ => ?_
  have := Loss.prob h i.2
  obtain ⟨B,hB⟩ := h.1.1.1
  let g (a : Pair) (y : ℝ) := if F.d + F.G * W F a < y then a.2 + y else 0
  have hm : Measurable (Function.uncurry g) :=
    Measurable.ite (measurableSet_lt
      (measurable_const.add (measurable_const.mul ((W_meas hr).comp measurable_fst)))
      measurable_snd) (measurable_fst.snd.add measurable_snd) measurable_const
  have he (a : Pair) (ha : a.2 ∈ unit) :
      (∫ y, g a y ∂F.E.G.law i) = ∫ y in Ioi (F.threshold a.1 a.2), a.2 + y ∂F.E.G.law i := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [Set.indicator,mem_Ioi,g,Reduction.threshold,← W_eq ha,Prod.mk.eta]
  have hae : ∀ᵐ a : Pair ∂timeLaw, a.2 ∈ unit :=
    (measurePreserving_snd (μ := uniform)).quasiMeasurePreserving.ae uniform_mem
  have hl := (live_meas F.plan).mul ((survive_meas h hr (S:= F.labels \ {i.val}) sdiff_subset).mul
    (int_meas (μ:=F.E.G.law i) hm))
  refine Integrable.of_bound (hl.aestronglyMeasurable.congr ?_) (1+B) ?_
  · filter_upwards [hae] with a ha
    simp only [Pi.mul_apply,he a ha,← survive_eq ha,Prod.mk.eta]
  · filter_upwards [hae] with a ha
    rw [← he a ha,← survive_eq ha,norm_mul,norm_mul]
    refine (mul_le_of_le_one_left (by positivity) (ind_norm _)).trans
      ((mul_le_of_le_one_left (by positivity) (norm_le (survive_mem h hr sdiff_subset _))).trans ?_)
    have hb : ∀ᵐ y ∂F.E.G.law i, ‖g a y‖ ≤ 1+B := by
      filter_upwards [(hB.2.2.1 i i.2.1).1.2.1,(hB.2.2.1 i i.2.1).2] with y hn hy
      unfold g
      split
      · rw [Real.norm_of_nonneg (add_nonneg ha.1 hn)]
        exact add_le_add ha.2 hy
      · rw [norm_zero]
        exact add_nonneg zero_le_one hB.1
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const hb

end Sharp.Fixed.Copy
