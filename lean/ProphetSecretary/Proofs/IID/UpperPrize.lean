module

public import ProphetSecretary.Proofs.IID.Prophet
public import ProphetSecretary.Proofs.IID.BellmanODE
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped Classical

namespace Sharp.IID.Upper
open Ranked.BellmanODE

variable (I : Ranked)

lemma split_prize_ranks {c : ℝ} (hc : 0 < c) :
    volume.restrict (Ioo 0 (I.rate + c)) =
      volume.restrict (Ioo 0 c) + I.ranks.map (fun z => z + c) := by
  have hp := (measurePreserving_add_right volume c).restrict_preimage
    (measurableSet_Ioo (a := c) (b := I.rate + c))
  rw [show (fun z : ℝ => z + c) ⁻¹' Ioo c (I.rate + c) = Ioo 0 I.rate by
    ext z; simp] at hp
  rw [Ranked.ranks, hp.map_eq, restrict_Ioo_eq_restrict_Ioc, restrict_Ioo_eq_restrict_Ioc,
    restrict_Ioo_eq_restrict_Ioc, ← Measure.restrict_union
      (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
    Ioc_union_Ioc_eq_Ioc hc.le (le_add_of_nonneg_left I.hr.le)]

variable (J : ℝ)

def withPrize (z : ℝ) := if z ≤ 1/J then J else I.x (z - 1/J)

lemma prize_shifted (z : ℝ) (hz : 0 < z) : withPrize I J (z + 1/J) = I.x z := by
  rw [withPrize, ite_eq_right (not_le.mpr (lt_add_of_pos_left _ hz)), add_sub_cancel_right]

/-- Prepend an independent stream of prizes of size J and rate 1/J.
Ties with the original highest reward are allowed. -/
def prize (hb : ∀ z ∈ Ioo (0:ℝ) I.rate, I.x z ≤ J) (hj : I.d < J) : Ranked := by
  have hc : 0 < 1 / J := one_div_pos.mpr (I.hd.trans_lt hj)
  have hm : Measurable (withPrize I J) :=
    Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      (I.measurable.comp (measurable_id.sub measurable_const))
  have hl : ∀ᵐ z ∂volume.restrict (Ioo 0 (I.rate + 1/J)), I.d < withPrize I J z := by
    rw [split_prize_ranks I hc, ae_add_measure_iff,
      ae_map_iff (show Measurable (fun z : ℝ => z + 1/J) by fun_prop).aemeasurable (measurableSet_lt measurable_const hm)]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      rwa [withPrize, ite_eq_left hz.2.le]
    · filter_upwards [I.ranks_ae, I.higher] with z hz h
      rwa [prize_shifted I J z hz.1]
  have submem {z : ℝ} (hz : z ∈ Ioo 0 (I.rate + 1/J)) (ht : ¬z ≤ 1/J) :
      z - 1/J ∈ Ioo 0 I.rate :=
    ⟨sub_pos.mpr (lt_of_not_ge ht), sub_lt_iff_lt_add.mpr hz.2⟩
  refine ⟨I.d, I.rate + 1/J, withPrize I J, I.hd, add_pos I.hr hc, hm, ?_, hl, ?_⟩
  · intro z hz w hw hzw
    unfold withPrize
    by_cases hw' : w ≤ 1/J
    · rw [ite_eq_left hw', ite_eq_left (hzw.trans hw')]
    rw [ite_eq_right hw']
    split_ifs with hz'
    · exact hb _ (submem hw hw')
    · exact I.anti (submem hz hz') (submem hw hw') (sub_le_sub_right hzw _)
  · apply Integrable.of_bound hm.aestronglyMeasurable J
    filter_upwards [hl, ae_restrict_mem measurableSet_Ioo] with z hlz hz
    rw [Real.norm_eq_abs, abs_of_nonneg (I.hd.trans hlz.le), withPrize]
    split_ifs with h
    · exact le_rfl
    · exact hb _ (submem hz h)

variable (hb : ∀ z ∈ Ioo (0:ℝ) I.rate, I.x z ≤ J) (hj : I.d < J)

private lemma prize_split (f : ℝ → ℝ → ℝ)
    (hi : Integrable (fun z => f z ((prize I J hb hj).x z)) (prize I J hb hj).ranks) :
    (∫ z, f z ((prize I J hb hj).x z) ∂(prize I J hb hj).ranks) =
      (∫ z in Ioo 0 (1/J), f z J) + ∫ z, f (z+1/J) (I.x z) ∂I.ranks := by
  have hc : 0 < 1/J := one_div_pos.mpr (I.hd.trans_lt hj)
  have hs : (prize I J hb hj).ranks = _ := split_prize_ranks I hc
  rw [hs] at hi ⊢
  rw [integral_add_measure hi.left_of_add_measure hi.right_of_add_measure,
    integral_map (show Measurable (fun z : ℝ => z + 1/J) by fun_prop).aemeasurable
      hi.right_of_add_measure.aestronglyMeasurable]
  congr 1
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro z hz
    change f z (withPrize I J z) = _
    rw [withPrize, ite_eq_left hz.2.le]
  · apply integral_congr_ae
    filter_upwards [I.ranks_ae] with z hz
    change f (z+1/J) (withPrize I J (z+1/J)) = _
    rw [prize_shifted I J z hz.1]

theorem prize_gain {s y : ℝ} (hs : 0 ≤ s) (hy : 0 ≤ y) :
    gain (prize I J hb hj) s y ≤ gain I s y + s := by
  have hJ := I.hd.trans_lt hj
  have hc := one_div_pos.mpr hJ
  unfold gain
  rw [prize_split I J hb hj (fun _ x => pos (s*x - y)) (gain_int _ s y),
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hc.le, sub_zero, add_comm]
  apply add_le_add le_rfl
  calc
    _ ≤ 1/J * (s*J) := mul_le_mul_of_nonneg_left
      (max_le (sub_le_self _ hy) (mul_nonneg hs hJ.le)) hc.le
    _ = _ := by field_simp

theorem prize_prophet :
    (prize I J hb hj).game.P = J*(1-exp (-(1/J))) + exp (-(1/J))*I.game.P := by
  have hc := one_div_pos.mpr (I.hd.trans_lt hj)
  have hw : (∫ z in Ioo 0 (1/J), Ranked.win z) = 1 - exp (-(1/J)) := by
    unfold Ranked.win
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hc.le,
      intervalIntegral.integral_comp_neg, integral_exp, neg_zero, exp_zero]
  rw [Ranked.prophet_value, I.prophet_value,
    prize_split I J hb hj (fun z x => Ranked.win z * x) (Ranked.win_weight_integrable _),
    integral_mul_const, hw]
  have ht (z : ℝ) : Ranked.win (z + 1/J) * I.x z =
      exp (-(1/J)) * (Ranked.win z * I.x z) := by
    rw [Ranked.win, neg_add, exp_add, Ranked.win]
    ring
  simp_rw [ht]
  rw [integral_const_mul, show (prize I J hb hj).rate = I.rate + 1/J from rfl,
    show (prize I J hb hj).d = I.d from rfl, neg_add, exp_add]
  ring

end Sharp.IID.Upper
