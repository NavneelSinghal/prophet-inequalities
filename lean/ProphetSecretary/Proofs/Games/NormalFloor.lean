module

public import ProphetSecretary.Proofs.Games.Rate
public import ProphetSecretary.Proofs.Games.CalPrior
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! A positive lower bound for the maximum must come from a label.
Only finitely many labels can be certain to exceed half this bound. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Normalize
open Game

variable {G : Game} {B x : ℝ}

private theorem finite_tail (hx : 0 ≤ x) (ht : G.intensity (Ioi x) < ⊤) :
    (∑' i : ℕ, if i ∈ G.active then G.law i (Ioi x) else 0) ≠ ⊤ := by
  rw [intensity,add_apply,Measure.sum_apply _ measurableSet_Ioi] at ht
  have hh := ((le_add_left le_rfl).trans_lt ht).ne
  convert hh using 2
  funext i
  by_cases hi : i ∈ G.active
  · simp [hi,Measure.restrict_apply measurableSet_Ioi,inter_eq_left.mpr (Ioi_subset_Ioi hx)]
  · simp [hi]

private theorem labels_pos (h : G.bounded B) (hx : 0 ≤ x) (ht : G.intensity (Ioi x) < ⊤)
    (ha : ∀ i ∈ G.active, 0 < G.law i (Iic x)) : 0 < Slots.labelCDF G x := by
  have hs : Summable (fun i : G.active => (G.law i).real (Ioi x)) := by
    refine ((ENNReal.summable_toReal (finite_tail hx ht)).subtype (fun i => i ∈ G.active)).congr ?_
    intro i
    simp [i.property,measureReal_def]
  have hp (i : G.active) : 0 < 1 - (G.law i).real (Ioi x) := by
    have := (h.2.2.1 i i.property).1.1
    rw [← compl_Iic,measureReal_compl measurableSet_Iic,probReal_univ,sub_sub_cancel]
    exact ENNReal.toReal_pos (ha i i.property).ne' (measure_ne_top _ _)
  have hl : Summable (fun i : G.active => log (1 - (G.law i).real (Ioi x))) := by
    simpa only [sub_eq_add_neg,Pi.neg_apply] using Real.summable_log_one_add_of_summable hs.neg
  have he : 0 < (Slots.labelCDF G x).toReal := by
    rw [labelCDF_real h,← Real.rexp_tsum_eq_tprod hp hl]
    exact exp_pos _
  exact ENNReal.toReal_pos_iff.mp he |>.1

/-- At finite tail intensity the probability of avoiding every amount
above x is positive whenever each label individually can avoid it. -/
theorem void_pos (h : G.bounded B) (hx : 0 ≤ x) (ht : G.intensity (Ioi x) < ⊤)
    (ha : ∀ i ∈ G.active, 0 < G.law i (Iic x)) : 0 < G.sample {w | G.M w ≤ x} := by
  have hv : IsFiniteMeasure (G.ν.restrict (Ioi x)) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact (stream_le_intensity G _).trans_lt ht
  have he : Slots.streamCDF G.ν x = Slots.streamCDF (G.ν.restrict (Ioi x)) x := by
    refine tprod_congr fun k => ?_
    have := band_finite h k
    rw [Slots.maxLaw_Iic _ hx,Slots.maxLaw_Iic _ hx,measureReal_restrict_apply measurableSet_Ioi,
      measureReal_restrict_apply measurableSet_Ioi,
      measureReal_restrict_apply (measurableSet_Ioi.inter (band_measurable k)),
      inter_eq_left.mpr inter_subset_left]
  have hm := Slots.maximum_Iic h hx
  rw [Measure.map_apply G.measurable_M measurableSet_Iic,he,Slots.streamCDF,
    (Slots.band_hasProd _ hx).tprod_eq,Slots.maxLaw_Iic _ hx] at hm
  change 0 < G.sample (G.M ⁻¹' Iic x)
  rw [hm]
  exact pos_iff_ne_zero.mpr (mul_ne_zero (labels_pos h hx ht ha).ne'
    (ENNReal.ofReal_pos.mpr (exp_pos _)).ne')

/-- Among the finitely many labels that almost surely exceed half the
given floor, choose the largest lower support endpoint. Above that
endpoint every label can be small, so the maximum can also be small. -/
theorem distinguished (h : G.Extremal)
    (hp : ∃ b > (0:ℝ), ∀ᵐ w ∂G.sample, b ≤ G.M w) :
    ∃ i ∈ G.active, ∃ d > (0:ℝ), (∀ᵐ x ∂G.law i, d ≤ x) ∧
      ∀ x > d, 0 < G.sample {w | G.M w ≤ x} := by
  obtain ⟨B,hG⟩ := h.1.1
  obtain ⟨b,hb,hm⟩ := hp
  let S := {i ∈ G.active | G.law i (Iic (b/2)) = 0}
  have ht := hG.2.2.2.2.2 _ (half_pos hb)
  have hs : S.Finite := by
    refine (ENNReal.finite_const_le_of_tsum_ne_top (finite_tail (half_pos hb).le ht)
      one_ne_zero).subset ?_
    rintro i ⟨hi,hz⟩
    have := (hG.2.2.1 i hi).1.1
    simp [hi,← compl_Iic,prob_compl_eq_one_sub measurableSet_Iic,hz]
  have hn : S.Nonempty := by
    by_contra he
    have hpos := void_pos hG (half_pos hb).le ht
      (fun i hi => pos_iff_ne_zero.mpr fun hz => he ⟨i,hi,hz⟩)
    exact hpos.ne' (measure_eq_zero_iff_ae_notMem.mpr
      (hm.mono fun _ hw => ((half_lt_self hb).trans_le hw).not_ge))
  let d (i : ℕ) := sInf (G.law i).support
  have hd (i : ℕ) (hi : i ∈ S) : b/2 ≤ d i ∧ d i ∈ (G.law i).support ∧
      ∀ᵐ x ∂G.law i, d i ≤ x := by
    have := (hG.2.2.1 i hi.1).1.1
    have ha : ∀ᵐ x ∂G.law i, x ∈ (G.law i).support := Measure.support_mem_ae
    have hl : (G.law i).support ⊆ Ici (b/2) :=
      Measure.support_subset_of_isClosed isClosed_Ici
        ((measure_eq_zero_iff_ae_notMem.mp hi.2).mono fun _ hx => (lt_of_not_ge hx).le)
    have hbb : BddBelow (G.law i).support := ⟨b/2,fun _ hx => hl hx⟩
    have hd' : d i ∈ (G.law i).support := Measure.isClosed_support.csInf_mem ha.exists hbb
    exact ⟨hl hd',hd',ha.mono fun _ hx => csInf_le hbb hx⟩
  obtain ⟨i,hi,hmax⟩ := exists_max_image S d hs hn
  have hd' := hd i hi
  have hpos := (half_pos hb).trans_le hd'.1
  refine ⟨i,hi.1,d i,hpos,hd'.2.2,?_⟩
  intro x hx
  have hxp := hpos.trans hx
  refine void_pos hG hxp.le (hG.2.2.2.2.2 x hxp) ?_
  intro k hk
  by_cases hks : k ∈ S
  · exact (Measure.mem_support_iff_forall _).mp (hd k hks).2.1 (Iic x)
      (Iic_mem_nhds ((hmax k hks).trans_lt hx))
  · have hh : 0 < G.law k (Iic (b/2)) := pos_iff_ne_zero.mpr fun hz => hks ⟨hk,hz⟩
    exact hh.trans_le (measure_mono (Iic_subset_Iic.mpr (hd'.1.trans hx.le)))

end Sharp.PS.Normalize
