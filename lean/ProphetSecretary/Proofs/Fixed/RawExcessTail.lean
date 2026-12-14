module

import all ProphetSecretary.Proofs.Prices.EarlyCostRate
import all ProphetSecretary.Proofs.Games.TrialCutoffTotal
import all ProphetSecretary.Proofs.Prices.OrdinaryK
public import ProphetSecretary.Proofs.Games.TrialCutoffData
public import ProphetSecretary.Proofs.Prices.AreaBounds
import Mathlib.Tactic.Linarith

/-! For the second estimate of fix.tex 953–958, integrate ordinary
success tails above d, first for an arbitrary finite collection of
pending labels. The ordinary intensity is bounded by the negative log
of the distribution function, which is constant below d. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Fixed
open Game PS Prices.Area
variable {E : Normal} {S : Set ℕ} {x : ℝ}

private theorem finite_tail (h : E.valid) (hS : S ⊆ E.ordinary.active) (A : Finset S)
    (hx : x ∈ Icc 0 E.G.V) :
    E.G.ν.real (Ioi x) + (∑ i ∈ A, (E.G.law i).real (Ioi x)) ≤ -log (E.F x) := by
  let e : S → E.ordinary.active := fun i => ⟨i,hS i.property⟩
  have he : Function.Injective e := fun _ _ he => Subtype.ext (congrArg (fun x : E.ordinary.active => x.val) he)
  have ht := (Prices.Early.part_sum h hx.1).sum_le_tsum (A.image e)
    (fun _ _ => measureReal_nonneg)
  rw [Finset.sum_image he.injOn] at ht
  have hu := Prices.Early.intensity_le_log h hx.1 hx.2
  have ha : Ioc x E.G.V =ᵐ[E.ordinary.intensity] Ioi x :=
    (Prices.Early.intensity_range h).mono fun _ hy => ⟨fun h => h.1,fun h => ⟨h,hy.2⟩⟩
  rw [measureReal_congr ha,Prices.Early.F_top h,log_one,zero_sub,
    Prices.Early.tail_eq h hx.1] at hu
  exact (add_le_add le_rfl ht).trans hu

private theorem finite_tail_sum (h : E.valid) (hS : S ⊆ E.ordinary.active) (A : Finset S)
    (hx : x ∈ Ioc 0 E.G.V) :
    (Iic E.d).indicator (fun _ => E.rate) x + Cutoff.tail E.G.ν E.d x +
      (∑ i ∈ A, Cutoff.tail (E.G.law i) E.d x) ≤ -log (E.F x) := by
  by_cases hd : E.d < x
  · simpa only [Cutoff.tail,indicator_of_mem (show x ∈ Ioi E.d from hd),
      indicator_of_notMem (show x ∉ Iic E.d from hd.not_ge),zero_add] using
      finite_tail h hS A (Ioc_subset_Icc_self hx)
  · have he := Prices.Ordinary.F_low h (show x ∈ Ico 0 E.a from
      ⟨hx.1.le,(le_of_not_gt hd).trans_lt (d_lt h)⟩)
    simp only [Cutoff.tail,indicator_of_notMem (show x ∉ Ioi E.d from hd),
      indicator_of_mem (show x ∈ Iic E.d from le_of_not_gt hd),Finset.sum_const_zero,add_zero,he]
    exact le_rfl

theorem finite_excess (h : E.valid) (hS : S ⊆ E.ordinary.active) (A : Finset S) :
    (∫ y, y-E.d ∂E.G.ν) + (∑ i ∈ A, (E.odds i * (E.mean i-E.d)) * (1-E.pᵢ i)) ≤
      E.KO - E.d*E.rate := by
  have := D_prob h
  have : IsFiniteMeasure E.G.ν := ⟨(First.stream_pos (Cutoff.unit h)).1⟩
  have hd := (d_pos h).le
  have hv : E.d ≤ E.G.V := by
    obtain ⟨_,hl,hu⟩ := ((Prices.Early.D_ge h).and ((bound h).2.2.1 0 (active h)).2).exists
    exact hl.trans hu
  let μ := volume.restrict (Ioc (0:ℝ) E.G.V)
  let a := (Iic E.d).indicator (fun _ => E.rate)
  have hi : Integrable a μ := (integrable_const _).indicator measurableSet_Iic
  have he : (∫ t, a t ∂μ) = E.d*E.rate := by
    unfold a μ
    rw [integral_indicator_const _ measurableSet_Iic,
      measureReal_restrict_apply measurableSet_Iic,inter_comm,Ioc_inter_Iic,min_eq_right hv,
      volume_real_Ioc_of_le hd,sub_zero,smul_eq_mul]
  have ht := Cutoff.tail_int E.G.ν E.d E.G.V
  have hν : (∫ t, Cutoff.tail E.G.ν E.d t ∂μ) = ∫ y, y-E.d ∂E.G.ν := by
    rw [Cutoff.tail_eq ((bound h).2.2.2.1.mono fun _ hy => hy.2) hd]
    exact integral_congr_ae ((Cutoff.marks h).mono fun _ hy => max_eq_left (sub_nonneg.mpr hy))
  have hl (i : S) : (E.odds i * (E.mean i-E.d)) * (1-E.pᵢ i) =
      ∫ t, Cutoff.tail (E.G.law i) E.d t ∂μ := by
    have hh := Cutoff.part_eq h ⟨i,hS i.property⟩
    unfold Cutoff.part at hh
    rw [integral_div] at hh
    exact ((div_eq_iff (sub_pos.mpr (Cutoff.labels h _ (hS i.property)).1).ne').mp hh).symm
  have hj (i : S) (_ : i ∈ A) : Integrable (Cutoff.tail (E.G.law i) E.d) μ := by
    have := ((bound h).2.2.1 i (hS i.property).1).1.1
    exact Cutoff.tail_int _ _ _
  have hk : Integrable (fun x => -log (E.F x)) μ :=
    (Prices.Ordinary.ell_int h le_rfl (bound h).1).1
  have ha : Integrable (fun t => a t + Cutoff.tail E.G.ν E.d t) μ := hi.add ht
  rw [le_sub_iff_add_le,add_comm,← he,← hν,Normal.KO,intervalIntegral.integral_of_le (bound h).1]
  simp_rw [hl]
  rw [← integral_finsetSum A hj,← add_assoc,← integral_add hi ht,← integral_add ha
    (integrable_finsetSum A hj)]
  exact integral_mono_ae (ha.add (integrable_finsetSum A hj)) hk
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx => finite_tail_sum h hS A hx)

end Sharp.Fixed
