module

public import ProphetSecretary.Proofs.Fixed.RankCap
import ProphetSecretary.Proofs.Windows.Percentile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The descending quantile of the logarithmic measure, fix.tex:1290–1309.
The strict tail is the left endpoint of the rank interval for an atom.
The endpoint convention at rank zero is immaterial for integration. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Fixed.Rank
open Loss Windows.Percentile

variable {F : Reduction} {ρ y : ℝ}

theorem mark_meas (h : F.base) : Measurable (mark F) := by
  have := Copy.total_finite h
  exact measurable_quantile.comp (measurable_const.sub (measurable_id.div_const F.l))

theorem mark_le (h : F.base) (hρ : 0 < ρ) (hy : 0 ≤ y) :
    mark F ρ ≤ y ↔ F.logTotal.real (Ioi y) ≤ ρ := by
  have := Copy.total_finite h
  have hl := Gain.l_pos h
  have hn : F.logTotal univ ≠ 0 := (ENNReal.toReal_pos_iff.mp
    (show 0 < F.logTotal.real univ by rw [Copy.total_mass h]; exact hl)).1.ne'
  have he : (normalize F.logTotal).real (Iic y) =
      (F.l-F.logTotal.real (Ioi y))/F.l := by
    rw [normalize,ite_eq_right hn,measureReal_def,smul_apply,smul_eq_mul,
      ENNReal.toReal_mul,ENNReal.toReal_inv,← measureReal_def,← measureReal_def,
      ← compl_Ioi,measureReal_compl measurableSet_Ioi,Copy.total_mass h,div_eq_inv_mul]
  rw [mark,quantile_le (sub_lt_self _ (div_pos hρ hl)),and_iff_right hy,he,le_div_iff₀ hl,
    sub_mul,one_mul,div_mul_cancel₀ _ hl.ne',sub_le_sub_iff_left]
  
theorem mark_tail (h : F.base) :
    ∀ᵐ ρ ∂volume.restrict (Ioc 0 F.l), F.logTotal.real (Ioi (mark F ρ)) ≤ ρ := by
  have := Copy.total_finite h
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
  have hn : 0 ≤ mark F ρ := (quantile_spec
    (sub_lt_self _ (div_pos hρ.1 (Gain.l_pos h)))).1
  exact (mark_le h hρ.1 hn).mp le_rfl

theorem total_gt (h : F.base) : ∀ᵐ y ∂F.logTotal, F.d < y := by
  rw [Reduction.logTotal,ae_iff,Measure.sum_apply_of_countable]
  exact tsum_eq_zero_iff.mpr fun i => ae_iff.mp (h.2.2.2.2.2.2.2.2.2.2 i i.2).2.2.2.1

theorem mark_map (h : F.base) :
    MeasurePreserving (mark F) (volume.restrict (Ioc 0 F.l)) F.logTotal := by
  have := Copy.total_finite h
  refine ⟨mark_meas h,Measure.ext_of_Iic _ _ ?_⟩
  intro y
  rw [Measure.map_apply (mark_meas h) measurableSet_Iic]
  rcases le_or_gt 0 y with hy|hy
  · have he : mark F ⁻¹' Iic y =ᵐ[volume.restrict (Ioc 0 F.l)]
        Ici (F.logTotal.real (Ioi y)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
      exact mark_le h hρ.1 hy
    rw [measure_congr he,Measure.restrict_apply measurableSet_Ici,
      measure_congr (Ioi_ae_eq_Ici.symm.inter (Filter.EventuallyEqSet.rfl)),
      inter_comm,Ioc_inter_Ioi,max_eq_right measureReal_nonneg,volume_Ioc,
      ← ofReal_measureReal (μ := F.logTotal) (s := Iic y),← compl_Ioi,
      measureReal_compl measurableSet_Ioi,Copy.total_mass h]
  · have hz : F.logTotal (Iic y) = 0 := measure_eq_zero_iff_ae_notMem.mpr
      ((total_gt h).mono fun _ hz => (hy.trans ((d_pos h).trans hz)).not_ge)
    rw [hz]
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
    have hn : 0 ≤ mark F ρ := (quantile_spec
      (sub_lt_self _ (div_pos hρ.1 (Gain.l_pos h)))).1
    exact (hy.trans_le hn).not_ge

theorem x_meas (h : F.base) : Measurable (x F) :=
  (normalizeMark_meas F).comp (mark_meas h)

theorem x_mem (h : F.base) (hc : F.bounded (H F)) :
    ∀ᵐ ρ ∂volume.restrict (Ioc 0 F.l), x F ρ ∈ Icc 0 1 := by
  have := Copy.total_finite h
  have hu : ∀ᵐ y ∂F.logTotal, y ≤ F.d + H F := by
    rw [ae_iff]
    simp only [not_le]
    change F.logTotal (Ioi (F.d + H F)) = 0
    rw [← measureReal_eq_zero_iff,Copy.total_tail h (add_nonneg (d_pos h).le (cap_bound h hc).1)]
    refine (tsum_congr (g := fun _ : F.labels => (0:ℝ)) ?_).trans tsum_zero
    intro i
    have := Loss.prob h i.property
    have ht : F.tail i (F.d + H F) = 0 := (measureReal_eq_zero_iff).mpr
      (measure_eq_zero_iff_ae_notMem.mpr ((hc i i.property).mono fun _ hy =>
        not_lt.mpr (by linarith only [hy])))
    simp [Reduction.logTail,ht]
  filter_upwards [(mark_map h).quasiMeasurePreserving.ae ((total_gt h).and hu)] with ρ hρ
  have he := (cap_bound h hc).2.trans h.2.2.2.2.2.2.2.2.1
  exact ⟨div_nonneg (sub_nonneg.mpr hρ.1.le) (scale_pos h).le,
    (div_le_one (scale_pos h)).mpr (by linarith only [he,hρ.2])⟩

end Sharp.Fixed.Rank
