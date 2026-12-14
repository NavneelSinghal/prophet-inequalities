module

public import ProphetSecretary.Proofs.Fixed.CopyAdjustmentTime
public import ProphetSecretary.Proofs.Fixed.CopyPaymentInt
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

def balance (F : Reduction) (φ : Fn) (z t : ℝ) :=
  F.survive F.labels z t * (above F.logTotal (F.threshold z t) -
    (F.G * φ (F.plan.W z t) - 1))

theorem decomposition (h : F.base) (hr : Regular F) (φ : Fn)
    {g : Pair → ℝ} (hg : Integrable g timeLaw)
    (he : g =ᵐ[timeLaw] lift F (balance F φ)) :
    F.plan.average (payment F) = F.plan.average (cost F φ) - F.lossSum + ∫ a, g a ∂timeLaw := by
  let := (finite_labels h).fintype
  let m := fun a => ∑ i : F.labels, lift F (gap F i) a
  have hm : Integrable m timeLaw := integrable_finsetSum _ (fun i _ => gap_int h hr i.2)
  have hp : Integrable (lift F (payment F)) timeLaw := payment_int h hr
  have hc : lift F (cost F φ) =ᵐ[timeLaw] fun a => lift F (payment F) a + m a - g a := by
    filter_upwards [ae_time,he] with ⟨z,t⟩ ht hx
    rw [hx]
    simp only [m,lift,point h hr z t ht φ,tsum_fintype,balance,← Finset.mul_sum]
    ring
  have hi : Integrable (lift F (cost F φ)) timeLaw := ((hp.add hm).sub hg).congr hc.symm
  have hl : F.lossSum = ∫ a, m a ∂timeLaw := by
    unfold Reduction.lossSum m
    rw [tsum_fintype, integral_finsetSum _ (fun i _ => gap_int h hr i.2)]
    exact Finset.sum_congr rfl fun i _ => avg (gap_int h hr i.2)
  rw [avg hp,avg hi,hl,integral_congr_ae hc,
    integral_sub (show Integrable (fun a => lift F (payment F) a + m a) timeLaw from hp.add hm) hg,
    integral_add hp hm]
  ring

def rebate (F : Reduction) (z t : ℝ) :=
  F.survive F.labels z t * ∫ y, pos (F.threshold z t-y) ∂F.logTotal

theorem rebate_int (h : F.base) (hp : F.linearPlan) (hr : Regular F) :
    Integrable (lift F (rebate F)) timeLaw := by
  have := total_finite h
  have hs := affine_shape h hp
  let K := F.d + F.G*F.plan.U 1
  let g (a : Pair) (y : ℝ) := pos (F.d + F.G*W F a-y)
  have hm : Measurable (Function.uncurry g) :=
    ((measurable_const.add (measurable_const.mul
      ((W_meas hr).comp measurable_fst))).sub measurable_snd).max measurable_const
  have hm' := (live_meas F.plan).mul ((survive_meas h hr subset_rfl).mul
    (int_meas (μ := F.logTotal) hm))
  refine Integrable.of_bound (hm'.aestronglyMeasurable.congr ?_) (pos K * F.logTotal.real univ) ?_
  · filter_upwards [ae_time] with ⟨z,t⟩ ht
    simp only [Pi.mul_apply,lift,rebate,g,Reduction.threshold,W_eq ht,survive_eq ht]
  · filter_upwards [ae_time] with ⟨z,t⟩ ht
    change t ∈ Icc (0:ℝ) 1 at ht
    have hu := one_sub_mem ht
    have hp : F.plan.W z t ≤ F.plan.U 1 := by
      have hU := hs.mono hu (right_mem_Icc.mpr zero_le_one) hu.2
      rw [Schedule.W]
      split
      · exact hU
      · exact (hs.order _ hu).trans hU
    have hx : F.threshold z t ≤ K :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (scale_pos h).le)
    simp only [lift,rebate,← survive_eq ht,norm_mul]
    refine (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (ind_norm _)).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (norm_le (survive_mem h hr subset_rfl _))).trans ?_)
    apply norm_integral_le_of_norm_le_const
    filter_upwards [total_nonneg h] with y hy
    rw [Real.norm_of_nonneg (show 0 ≤ pos (F.threshold z t - y) from le_max_right _ _)]
    exact max_le_max ((sub_le_self _ hy).trans hx) le_rfl

theorem ref_int (hν : F.referenceLaw ν) :
    IntegrableOn (fun y => ν.real (Ioi y)) (Ioi (0:ℝ)) := by
  have : IsFiniteMeasure ν := ⟨hν.1⟩
  obtain ⟨B,hB⟩ := hν.2.2.1
  have hi : Integrable ((Iic B).indicator (fun _ => ν.real univ))
      (volume.restrict (Ioi 0)) := by
    apply (integrable_indicator_iff measurableSet_Iic).mpr
    refine integrableOn_const ?_
    rw [Measure.restrict_apply measurableSet_Iic,inter_comm,
      show Ioi (0:ℝ) ∩ Iic B = Ioc 0 B from rfl, volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hm : Antitone (fun y => ν.real (Ioi y)) :=
    fun _ _ hab => measureReal_mono (Ioi_subset_Ioi hab)
  refine hi.mono' hm.measurable.aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg measureReal_nonneg]
  by_cases hy : y ∈ Iic B
  · rw [indicator_of_mem hy]
    exact measureReal_mono (subset_univ _)
  · rw [indicator_of_notMem hy]
    apply le_of_eq
    rw [measureReal_eq_zero_iff]
    apply measure_eq_zero_iff_ae_notMem.mpr
    exact hB.mono fun _ hx => (hx.2.trans (lt_of_not_ge hy).le).not_gt

end Adjust

open Adjust

theorem pay_linear (h : F.base) (hp : F.linearPlan) :
    F.plan.average (payment F) =
      F.plan.average (cost F (fun x => 1-F.l*x)) - F.lossSum + F.refund := by
  have hr := regular prices_continuous h (Or.inl hp)
  have hi := rebate_int h hp hr
  rw [show F.refund = ∫ a, lift F (rebate F) a ∂timeLaw from avg hi]
  apply decomposition h hr _ hi
  exact .of_forall fun a => by simp only [lift,rebate,balance,Reduction.threshold,linear_gap h hp]

theorem pay_stream (h : F.base) (hν : F.referenceLaw ν) :
    F.plan.average (payment F) = F.plan.average (cost F (Loss.drift F ν)) - F.lossSum +
      ∫ y in Ioi (0:ℝ), F.R y * (F.logTotal.real (Ioi y) - ν.real (Ioi y)) := by
  have hr := regular prices_continuous h (Or.inr ⟨ν,hν⟩)
  have hi : IntegrableOn (fun y => F.logTotal.real (Ioi y) - ν.real (Ioi y)) (Ioi 0) :=
    (total_tails h le_rfl).sub (ref_int hν)
  rw [← term_integral h hr hi]
  apply decomposition h hr _ (term_int h hr subset_rfl hi)
  filter_upwards [ae_time] with ⟨z,t⟩ ht
  have hx := (hr.choose_spec.2 z t ht).2
  simp only [lift,term,balance,Reduction.threshold,stream_gap h hν,above]
  unfold Reduction.threshold at hx
  rw [integral_sub (total_tails h hx) ((ref_int hν).mono_set (Ioi_subset_Ioi hx))]

end Sharp.Fixed.Copy
