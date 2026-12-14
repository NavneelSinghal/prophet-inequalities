module

import all ProphetSecretary.Proofs.Games.TrialCutoffTotal
public import ProphetSecretary.Proofs.Fixed.CopyAdjustmentTail

/-! The finite replacement in fix.tex 69–103 preserves the law of the
ordinary maximum. Consequently its log measure has the original tail
−log F and the same excess integral, including when there are atoms. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed
open Game PS

variable {F : Reduction} {E : Normal}

theorem raw_log_tail (h : F.base)
    (he : F.E.ordinary.sample.map F.E.O = E.ordinary.sample.map E.O)
    {x : ℝ} (hx : 0 ≤ x) : F.logTotal.real (Ioi x) = -log (E.F x) := by
  obtain ⟨B,hB⟩ := h.1.1.1
  have hn : F.E.ordinary.ν = 0 := h.2.1
  have : IsFiniteMeasure F.E.ordinary.ν := by rw [hn]; infer_instance
  have hp := congrArg (fun μ : Law => μ (Iic x)) he
  unfold Normal.O at hp
  rw [Measure.map_apply F.E.ordinary.measurable_M measurableSet_Iic,
    Measure.map_apply E.ordinary.measurable_M measurableSet_Iic] at hp
  have hc : E.F x = exp (-F.logTotal.real (Ioi x)) := by
    refine (congrArg ENNReal.toReal hp.symm).trans ?_
    change prob F.E.ordinary.sample (fun w => F.E.ordinary.M w ≤ x) = _
    rw [maximum_cdf (G := F.E.ordinary) (bounded_without hB 1) hx,hn,Copy.total_exp h hx]
    simp [Reduction.labels,Reduction.tail,Normal.ordinary,Game.without]
  rw [hc,log_exp,neg_neg]

theorem raw_rate (he : F.E.ordinary.sample.map F.E.O = E.ordinary.sample.map E.O) :
    F.l = E.rate := by
  have hp := congrArg (fun μ : Law => μ {0}) he
  unfold Normal.O at hp
  rw [Measure.map_apply F.E.ordinary.measurable_M (measurableSet_singleton _),
    Measure.map_apply E.ordinary.measurable_M (measurableSet_singleton _)] at hp
  have hq : F.E.q = E.q := congrArg ENNReal.toReal hp
  rw [Reduction.l,Normal.rate,Normal.rate,hq]

theorem raw_moment (h : F.base) (hE : E.valid) (hd : F.d = E.d)
    (he : F.E.ordinary.sample.map F.E.O = E.ordinary.sample.map E.O)
    (hm : ∀ᵐ y ∂F.logTotal, y ≤ E.G.V) :
    (∫ y, y-F.d ∂F.logTotal) = E.KO - E.rate*E.d := by
  have := Copy.total_finite h
  have hi : Integrable (fun y => y) F.logTotal := Copy.Adjust.total_int h
  have hu : (∫ y, y ∂F.logTotal) = E.KO := by
    have hc := Cutoff.tail_eq hm (le_refl (0:ℝ))
    rw [Normal.KO,intervalIntegral.integral_of_le hE.2.2.2.1.1]
    refine Eq.trans ?_ (hc.symm.trans ?_)
    · exact integral_congr_ae ((Copy.Adjust.total_nonneg h).mono fun y hy =>
        by simp [max_eq_left hy])
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    simp only [Cutoff.tail,indicator_of_mem (show x ∈ Ioi (0:ℝ) from hx.1),
      raw_log_tail h he hx.1.le]
  rw [integral_sub hi (integrable_const _),hu,integral_const,smul_eq_mul,Copy.total_mass h,
    raw_rate he,hd]

end Sharp.Fixed
