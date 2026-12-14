module

public import ProphetSecretary.Proofs.Games.RaiseData

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Raise
open Game
variable {G : Game} {B x b u : ℝ} {F : Game} {i j : ℕ} {y : ℝ} {μ : Law}

def rivalCDF (G : Game) (i : ℕ) (u : ℝ) :=
  prob G.sample (fun w => G.rivals (i+1) w ≤ u)

theorem Z_prob (h : Setup G i y) : IsProbabilityMeasure (Z G i y) := by
  have := sample_prob h.bound
  unfold Z
  infer_instance

theorem beat_mass (G : Game) (i : ℕ) (y : ℝ) :
    ((G.sample.map (G.rivals (i+1))).restrict (Iio y)).real univ = G.beat i y := by
  rw [Measure.real,Measure.restrict_apply_univ,Measure.map_apply
    (Prophet.rivals_meas G i) measurableSet_Iio]
  rfl

theorem Z_mass (h : Setup G i y) :
    ENNReal.ofReal (G.beat i y) • Z G i y =
      (G.sample.map (G.rivals (i+1))).restrict (Iio y) := by
  have := sample_prob h.bound
  let μ := (G.sample.map (G.rivals (i+1))).restrict (Iio y)
  have he : 0 < (μ univ).toReal := lt_of_lt_of_eq h.beat (beat_mass G i y).symm
  have hn := ENNReal.toReal_pos_iff.mp he
  change ENNReal.ofReal (G.beat i y) • normalize μ = μ
  rw [← beat_mass,Measure.real,ENNReal.ofReal_toReal hn.2.ne,normalize,ite_eq_right hn.1.ne',
    smul_smul,ENNReal.mul_inv_cancel hn.1.ne' hn.2.ne,one_smul]

theorem Z_ranges (h : Setup G i y) : ∀ᵐ z ∂Z G i y, z ∈ Ico 0 y := by
  refine normalized_ae ?_ ⟨le_rfl,h.level.1⟩
  have hm : ∀ᵐ x ∂G.sample.map (G.rivals (i+1)), 0 ≤ x :=
    (ae_map_iff (Prophet.rivals_meas G i).aemeasurable measurableSet_Ici).mpr
      (.of_forall (Prophet.rivals_nonneg G i))
  exact (ae_restrict_of_ae hm).and (ae_restrict_mem measurableSet_Iio)

theorem Z_cdf (h : Setup G i y) (x : ℝ) :
    (Z G i y).real (Iic x) * rivalCDF G i (max x y) = rivalCDF G i x := by
  have := sample_prob h.bound
  have := Z_prob h
  rcases le_or_gt y x with hx|hx
  · have hh : Z G i y (Iic x) = Z G i y univ :=
      measure_congr ((Z_ranges h).mono fun _ hz => iff_true_intro (show _ ∈ Iic x from hz.2.le.trans hx))
    rw [max_eq_left hx,measureReal_def,hh,measure_univ,ENNReal.toReal_one,one_mul]
  · have hm := congrArg (fun μ : Law => μ.real (Iic x)) (Z_mass h)
    simp only [Measure.real,smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal h.beat.le,
      Measure.restrict_apply measurableSet_Iic,inter_eq_left.mpr (Iic_subset_Iio.mpr hx),
      Measure.map_apply (Prophet.rivals_meas G i) measurableSet_Iic] at hm
    rw [max_eq_right hx.le,show rivalCDF G i y = G.beat i y from h.eq.symm,mul_comm]
    exact hm


theorem old_label (h : Setup G i y) (x : ℝ) :
    ((old G i y).law i).real (Iic x) = (G.law i).real (Iic x) * (Z G i y).real (Iic x) := by
  have := Z_prob h
  have he : (old G i y).law i =
      ((G.law i).prod (Z G i y)).map (fun p => max p.1 p.2) := by
    simp [old,raised,change,Z]
  have hm : Measurable (fun p : ℝ × ℝ => max p.1 p.2) := measurable_fst.max measurable_snd
  have hp : (fun p : ℝ × ℝ => max p.1 p.2) ⁻¹' Iic x = Iic x ×ˢ Iic x := by
    ext z; simp only [mem_preimage,mem_Iic,max_le_iff,mem_prod]
  rw [he,measureReal_def,Measure.map_apply hm measurableSet_Iic,hp,Measure.prod_prod,
    ENNReal.toReal_mul]
  rfl

theorem old_P (h : Setup G i y) (ho : (old G i y).bounded G.V)
    (hr : ∀ x ≥ (0:ℝ), rivalCDF (old G i y) i x = rivalCDF G i (max x y)) :
    (old G i y).P = G.P := by
  have := sample_prob ho
  have := sample_prob h.bound
  let D := old G i y
  have hl (x : ℝ) : prob D.sample (fun w => D.M w ≤ x) =
      prob G.sample (fun w => G.M w ≤ x) := by
    rcases le_or_gt 0 x with hx|hx
    · rw [Floor.cdf_eq ho (show i ∈ D.active from h.active),Floor.cdf_eq h.bound h.active,
        old_label h,mul_assoc]
      refine congrArg (_ * ·) ?_
      change _ * rivalCDF (old G i y) i x = rivalCDF G i x
      rw [hr x hx,Z_cdf h]
    · have h0 (F : Game) : {w | F.M w ≤ x} = ∅ :=
        eq_empty_of_forall_notMem fun w hw => hx.not_ge ((F.M_nonneg w).trans hw)
      simp [prob,h0]
  have hm : D.sample.map D.M = G.sample.map G.M := by
    apply Measure.ext_of_Iic
    intro x
    rw [Measure.map_apply D.measurable_M measurableSet_Iic,
      Measure.map_apply G.measurable_M measurableSet_Iic]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (hl x)
  have he := congrArg (fun μ : Law => ∫ x, id x ∂μ) hm
  rw [integral_map D.measurable_M.aemeasurable measurable_id.aestronglyMeasurable,
    integral_map G.measurable_M.aemeasurable measurable_id.aestronglyMeasurable] at he
  exact congrArg (G.J + ·) he

end Sharp.PS.Raise
