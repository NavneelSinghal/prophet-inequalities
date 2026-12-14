module

public import ProphetSecretary.Proofs.Games.FloorData
import Mathlib.Tactic.Ring

/-! The maximum after paying b on the low outcomes of one label has
the same law as the original maximum raised to b. Above b, each label
and each stream band has the same upper tail in both games. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Sharp.Cloud
namespace Sharp.PS.Floor
open Game

variable {G : Game} {i : ℕ} {b x : ℝ}

private theorem reset_cdf (μ : Law) {z : ℝ} (hz : z ≤ x) (hx : b ≤ x) :
    reset μ b z (Iic x) = μ (Iic x) := by
  have he := congrArg (fun ν : Law => ν (Iic x))
    (Measure.restrict_add_restrict_compl (μ := μ) (measurableSet_Ioi (a := b)))
  rw [compl_Ioi,add_apply,Measure.restrict_apply measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic,inter_eq_right.mpr (Iic_subset_Iic.mpr hx)] at he
  rw [reset,add_apply,Measure.restrict_apply measurableSet_Iic,smul_apply,smul_eq_mul,
    Measure.dirac_apply_of_mem (show z ∈ Iic x from hz),mul_one]
  exact he

private theorem labels_cdf (h : G.CompactGame) (hs : (single G b i).Enlarged)
    (hb : 0 < b) (hx : b ≤ x) :
    Slots.labelCDF (single G b i) x = Slots.labelCDF G x := by
  have he (j : ℕ) : (single G b i).law j (Iic x) = G.law j (Iic x) := by
    by_cases hj : j = i
    · subst j
      simp only [single,change,Function.update_self]
      exact reset_cdf _ hx hx
    · simp only [single,change,Function.update_of_ne hj,blank,stage,notMem_empty,ite_false]
      exact reset_cdf _ (hb.le.trans hx) hx
  refine tprod_congr fun j => ?_
  have ha : (single G b i).active = G.active := rfl
  by_cases hj : j ∈ G.active
  · have := (h.2.2.2.2.1.2.2.1 j hj).1.1
    have := (hs.1.choose_spec.2.2.1 j hj).1.1
    simp only [clocks,Slots.below,ha,hj,ite_true,Measure.prod_prod,he]
  · simp only [clocks,Slots.below,ha,hj,ite_false]

private theorem stream_cdf (h : G.CompactGame) (hx : b ≤ x) (hb : 0 < b) :
    Slots.streamCDF (G.ν.restrict (Ioi b)) x = Slots.streamCDF G.ν x := by
  have hG := h.2.2.2.2.1
  have : IsFiniteMeasure (G.ν.restrict (Ioi b)) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact (stream_le_intensity G _).trans_lt (hG.2.2.2.2.2 b hb)
  refine tprod_congr fun k => ?_
  have := band_finite hG k
  rw [Slots.maxLaw_Iic _ (hb.le.trans hx),Slots.maxLaw_Iic _ (hb.le.trans hx),
    measureReal_restrict_apply measurableSet_Ioi,measureReal_restrict_apply
      (measurableSet_Ioi.inter (band_measurable k)),measureReal_restrict_apply measurableSet_Ioi,
    inter_eq_left.mpr (inter_subset_left.trans (Ioi_subset_Ioi hx))]

private theorem below_floor (hi : i ∈ G.active) (hs : (single G b i).Enlarged) (hx : x < b) :
    (single G b i).sample.map (single G b i).M (Iic x) = 0 := by
  obtain ⟨B,hB⟩ := hs.1
  have := sample_prob hB
  have hi' : i ∈ (single G b i).active := hi
  have he : (single G b i).law i (Iic x) = 0 := by
    have hd : Iic x ∩ Ioi b = ∅ :=
      eq_empty_of_forall_notMem fun y hy => hx.not_ge (le_trans (le_of_lt hy.2) hy.1)
    simp only [single,change,Function.update_self]
    rw [reset,add_apply,Measure.restrict_apply measurableSet_Iic,
      hd,measure_empty,zero_add,smul_apply,Measure.dirac_apply,indicator_of_notMem
        (show b ∉ Iic x from hx.not_ge),smul_zero]
  rw [Measure.map_apply (single G b i).measurable_M measurableSet_Iic]
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  change prob (single G b i).sample (fun w => (single G b i).M w ≤ x) = 0
  rw [cdf_eq hB hi',Measure.real,he,ENNReal.toReal_zero,zero_mul]

theorem single_maximum (h : G.CompactGame) (hb : 0 < b) (hi : i ∈ G.active)
    (hs : (single G b i).Enlarged) :
    (single G b i).sample.map (single G b i).M =
      G.sample.map (fun w => max (G.M w) b) := by
  have hG := h.2.2.2.2.1
  obtain ⟨B,hB⟩ := hs.1
  have := sample_prob hG
  have := sample_prob hB
  have hm : Measurable (fun w => max (G.M w) b) := G.measurable_M.max measurable_const
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply hm measurableSet_Iic]
  rcases le_or_gt b x with hx|hx
  · have he : (fun w => max (G.M w) b) ⁻¹' Iic x = G.M ⁻¹' Iic x := by
      ext w
      simp [max_le_iff,hx]
    rw [he,← Measure.map_apply G.measurable_M measurableSet_Iic,
      Slots.maximum_Iic hB (hb.le.trans hx), Slots.maximum_Iic hG (hb.le.trans hx),
      labels_cdf h hs hb hx,show (single G b i).ν = G.ν.restrict (Ioi b) from rfl,stream_cdf h hx hb]
  · rw [below_floor hi hs hx]
    simp [preimage,max_le_iff,hx.not_ge]

theorem single_P (h : G.CompactGame) (hb : 0 < b) (hi : i ∈ G.active)
    (hs : (single G b i).Enlarged) :
    (single G b i).P = G.P + b * p G b - m G b := by
  have hG := h.2.2.2.2.1
  have := sample_prob hG
  let D := {w | G.M w ≤ b}
  have hd : MeasurableSet D := measurableSet_le G.measurable_M measurable_const
  have hm : Measurable (fun w => max (G.M w) b) := G.measurable_M.max measurable_const
  have he : (∫ w, (single G b i).M w ∂(single G b i).sample) =
      ∫ w, max (G.M w) b ∂G.sample := by
    have hh := congrArg (fun μ : Law => ∫ y, id y ∂μ) (single_maximum h hb hi hs)
    rw [integral_map (single G b i).measurable_M.aemeasurable
      measurable_id.aestronglyMeasurable,integral_map hm.aemeasurable
        measurable_id.aestronglyMeasurable] at hh
    exact hh
  have hm' : Integrable (fun w => max (G.M w) b) G.sample :=
    (integrable_M hG).sup (integrable_const b)
  have hlo : (∫ w in D, max (G.M w) b ∂G.sample) = p G b * b := by
    rw [← smul_eq_mul]
    change _ = G.sample.real D • b
    rw [← setIntegral_const]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hd] with w hw
    exact max_eq_right hw
  have hhi : (∫ w in Dᶜ, max (G.M w) b ∂G.sample) = ∫ w in Dᶜ, G.M w ∂G.sample := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hd.compl] with w hw
    exact max_eq_left (le_of_not_ge hw)
  rw [P,P,he,← integral_add_compl hd hm',hlo,hhi,← integral_add_compl hd (integrable_M hG),
    show (single G b i).J = G.J from rfl,m]
  unfold D
  ring

end Sharp.PS.Floor
