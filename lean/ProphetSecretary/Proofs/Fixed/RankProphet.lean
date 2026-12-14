module

public import ProphetSecretary.Proofs.Fixed.RankQuantile
public import ProphetSecretary.Proofs.Fixed.CopyProphet
import all ProphetSecretary.Proofs.Fixed.CopyProphet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The maximum above d comes from the first occupied log rank. The
density on ranks is exp(-ρ), with the residual probability paying no
excess. Compare strict tails to include atoms without a continuity
assumption, then eliminate the scale using the affine plan identity. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal Classical Sharp.Cloud
namespace Sharp.Fixed.Rank
open Loss Game IID.Finite
variable {F : Reduction}

private def firstRank (F : Reduction) :=
  (volume.restrict (Ioc 0 F.l)).withDensity fun ρ => ENNReal.ofReal (exp (-ρ))

private theorem first_finite (F : Reduction) : IsFiniteMeasure (firstRank F) := by
  have hi : IntegrableOn (fun ρ : ℝ => exp (-ρ)) (Ioc 0 F.l) := (by fun_prop :
    Continuous (fun ρ : ℝ => exp (-ρ))).integrableOn_Ioc
  exact isFiniteMeasure_withDensity hi.lintegral_lt_top.ne

private theorem first_tail (h : F.base) {y : ℝ} (hy : 0 ≤ y) :
    (firstRank F).real {ρ | y < mark F ρ} = 1 - exp (-F.logTotal.real (Ioi y)) := by
  have := Copy.total_finite h
  let t := F.logTotal.real (Ioi y)
  have ht : 0 ≤ t := measureReal_nonneg
  have hl : t ≤ F.l := (measureReal_mono (subset_univ _)).trans_eq (Copy.total_mass h)
  have he : {ρ | y < mark F ρ} =ᵐ[firstRank F] Iio t := by
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
    exact (not_le.symm.trans ((mark_le h hρ.1 hy).not.trans not_le))
  have hi : IntegrableOn (fun ρ : ℝ => exp (-ρ)) (Ioc 0 t) := (by fun_prop :
    Continuous (fun ρ : ℝ => exp (-ρ))).integrableOn_Ioc
  rw [measureReal_congr he,measureReal_def,firstRank,withDensity_apply _ measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio,inter_comm,
    show Ioc 0 F.l ∩ Iio t = Ioo 0 t by
      exact Set.ext fun r => ⟨fun hr => ⟨hr.1.1,hr.2⟩,
        fun hr => ⟨⟨hr.1,hr.2.le.trans hl⟩,hr.2⟩⟩,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc,← ofReal_integral_eq_lintegral_ofReal hi
      (.of_forall fun _ => (exp_pos _).le),ENNReal.toReal_ofReal
        (integral_nonneg fun _ => (exp_pos _).le),← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_comp_neg exp,integral_exp,neg_zero,exp_zero]

private theorem maximum_ge (h : F.base) :
    ∀ᵐ w ∂F.E.G.sample, F.d ≤ F.E.G.M w := by
  obtain ⟨B,hB⟩ := h.1.1.1
  have hi := h.2.2.2.1
  have := (hB.2.2.1 0 hi).1.1
  have hd : ∀ᵐ y ∂F.E.G.law 0, y = F.d := by
    rw [show F.E.G.law 0 = Measure.dirac F.d from h.2.2.2.2.1]
    simp
  have hp := measurePreserving_snd.comp (label_marginal hB 0 hi)
  filter_upwards [hp.quasiMeasurePreserving.ae hd,amounts_bounded hB] with w hw hb
  have hu : BddAbove (insert 0 (amount '' F.E.G.events w)) := by
    refine ⟨B,?_⟩
    rintro _ (rfl|⟨e,he,rfl⟩)
    · exact hB.1
    exact hb e he
  exact le_csSup hu (Or.inr ⟨_,mem_events.mpr ⟨.inl 0,hi,rfl⟩,hw⟩)

private theorem excess_mem (h : F.base) (hc : F.bounded (H F)) :
    ∀ᵐ ρ ∂volume.restrict (Ioc 0 F.l), mark F ρ-F.d ∈ Icc 0 F.G := by
  filter_upwards [x_mem h hc] with ρ hρ
  exact ⟨(by simpa using (le_div_iff₀ (scale_pos h)).mp hρ.1),(div_le_one (scale_pos h)).mp hρ.2⟩

private theorem prophet_excess (h : F.base) (hc : F.bounded (H F)) :
    F.E.G.P = 1 + F.d + ∫ ρ in Ioc 0 F.l, exp (-ρ) * (mark F ρ-F.d) := by
  obtain ⟨B,hB⟩ := h.1.1.1
  have := sample_prob hB
  have := first_finite F
  have hz : ∀ᵐ ρ ∂firstRank F, mark F ρ-F.d ∈ Icc 0 F.G :=
    (withDensity_absolutelyContinuous _ _).ae_le (excess_mem h hc)
  have hi : Integrable (fun ρ => mark F ρ-F.d) (firstRank F) := by
    refine Integrable.of_bound ((mark_meas h).sub measurable_const).aestronglyMeasurable F.G ?_
    exact hz.mono fun _ hr => by rw [Real.norm_eq_abs,abs_of_nonneg hr.1]; exact hr.2
  have he : (∫ w, F.E.G.M w - F.d ∂F.E.G.sample) = ∫ ρ, mark F ρ-F.d ∂firstRank F := by
    have hg : Integrable (fun w => F.E.G.M w - F.d) F.E.G.sample := (integrable_M hB).sub (integrable_const _)
    rw [hg.integral_eq_integral_meas_lt
      ((maximum_ge h).mono fun _ hw => sub_nonneg.mpr hw),
      hi.integral_eq_integral_meas_lt (hz.mono fun _ hr => hr.1)]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hdy : F.d < y+F.d := lt_add_of_pos_left _ hy
    simp only [lt_sub_iff_add_lt]
    change exceed F.E.G.sample F.E.G.M (y+F.d) = _
    rw [Copy.ordinary_exceed h ((d_pos h).trans hdy).le,first_tail h ((d_pos h).trans hdy).le]
    simp [ind,hdy.le]
  rw [integral_sub (integrable_M hB) (integrable_const _),integral_const,probReal_univ,one_smul,
    firstRank,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)] at he
  simp only [ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul] at he
  rw [Game.P,h.1.2.1,← he]
  ring

theorem prophet (h : F.base) (hp : F.linearPlan) (hc : F.bounded (H F)) :
    F.E.G.P/F.G = (1 + u F.l F.a) - ∫ ρ in (0:ℝ)..F.l, success ρ * x F ρ := by
  let m := volume.restrict (Ioc 0 F.l)
  let a (ρ : ℝ) := mark F ρ-F.d
  have ha : Integrable a m := by
    refine Integrable.of_bound ((mark_meas h).sub measurable_const).aestronglyMeasurable F.G ?_
    exact (excess_mem h hc).mono fun _ hr => by rw [Real.norm_eq_abs,abs_of_nonneg hr.1]; exact hr.2
  have he : Integrable (fun ρ => exp (-ρ) * a ρ) m := by
    refine ha.bdd_mul (c := 1) (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr hρ.1.le)
  have hg : F.G = 1 + ∫ ρ, a ρ ∂m := by
    have hm := integral_map (mark_map h).measurable.aemeasurable
      (show AEStronglyMeasurable (fun y => y-F.d)
        ((volume.restrict (Ioc 0 F.l)).map (mark F)) from
        (measurable_id.sub measurable_const).aestronglyMeasurable)
    rw [(mark_map h).map_eq] at hm
    exact hp.2.trans (congrArg (1 + ·) hm)
  have hd : F.d = F.G * u F.l F.a := h.2.2.2.2.2.2.2.2.2.1
  have hi : (∫ ρ in (0:ℝ)..F.l, success ρ * x F ρ) =
      ((∫ ρ, a ρ ∂m) - ∫ ρ, exp (-ρ)*a ρ ∂m)/F.G := by
    rw [intervalIntegral.integral_of_le (Gain.l_pos h).le,← integral_sub ha he,← integral_div]
    refine integral_congr_ae (.of_forall fun ρ => ?_)
    unfold success x Reduction.normalizeMark a
    ring
  rw [hi,prophet_excess h hc]
  change (1 + F.d + ∫ ρ, exp (-ρ) * a ρ ∂m)/F.G = _
  have := scale_pos h
  field_simp
  linarith only [hd,hg]

end Sharp.Fixed.Rank
