module

public import ProphetSecretary.Proofs.FO.SmoothingContinuity
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Free-order.tex lines 663–668. Add a uniform perturbation on (0,ε],
then independently replace the result with probability ε by an exponential
draw. The Radon–Nikodym derivative of the first component need only be
finite almost everywhere. Taking its real part before adding the exponential
component gives a version of the density positive at every positive x. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ENNReal

namespace Sharp.FO.Finish
variable {n : ℕ} {X Y : Family n}


variable {μ : Law} {ε : ℝ}

def noise (ε : ℝ) : Law := ENNReal.ofReal ε⁻¹ • volume.restrict (Ioc 0 ε)

theorem noise_prob (he : 0 < ε) : IsProbabilityMeasure (noise ε) := by
  constructor
  rw [noise,smul_apply,smul_eq_mul,Measure.restrict_apply_univ,Real.volume_Ioc,
    sub_zero,ENNReal.ofReal_inv_of_pos he,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr he).ne'
      ENNReal.ofReal_ne_top]

theorem noise_support (ε : ℝ) : ∀ᵐ t ∂noise ε, t ∈ Ioc 0 ε :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) _

theorem noise_int (he : 0 < ε) : Integrable id (noise ε) := by
  have := noise_prob he
  refine (integrable_const ε).mono' measurable_id.aestronglyMeasurable ?_
  filter_upwards [noise_support ε] with t ht
  simpa only [id_eq,Real.norm_eq_abs,abs_of_nonneg ht.1.le] using ht.2

def perturb (μ : Law) (ε : ℝ) := (μ.prod (noise ε)).map fun z => z.1 + z.2

theorem perturb_offer (hμ : Offer μ) (he : 0 < ε) : Offer (perturb μ ε) := by
  have := noise_prob he
  have := hμ.1
  have hm : Measurable (fun z : ℝ × ℝ => z.1 + z.2) := measurable_fst.add measurable_snd
  unfold perturb
  refine ⟨⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ,measure_univ]⟩, ?_, ?_⟩
  · rw [ae_map_iff hm.aemeasurable measurableSet_Ici]
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hμ.2.1,
      measurePreserving_snd.quasiMeasurePreserving.ae (noise_support ε)] with z hz ht
    exact add_nonneg hz ht.1.le
  · rw [integrable_map_measure measurable_id.aestronglyMeasurable hm.aemeasurable]
    exact (hμ.2.2.comp_fst _).add ((noise_int he).comp_snd _)

def positiveVolume : Law := volume.restrict (Ioi 0)

theorem perturb_ac (hμ : Offer μ) (he : 0 < ε) : perturb μ ε ≪ positiveVolume := by
  have := noise_prob he
  refine Measure.AbsolutelyContinuous.mk fun s hs hnull => ?_
  rw [positiveVolume,Measure.restrict_apply hs] at hnull
  have hm : Measurable (fun z : ℝ × ℝ => z.1+z.2) := measurable_fst.add measurable_snd
  rw [perturb,Measure.map_apply hm hs,Measure.prod_apply (hm hs)]
  refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
  filter_upwards [hμ.2.1] with x hx
  apply Measure.smul_absolutelyContinuous
  rw [Measure.restrict_apply ((hm hs).preimage (f := Prod.mk x) (measurable_const.prodMk measurable_id))]
  refine measure_mono_null ?_ ((measure_preimage_add volume x _).trans hnull)
  intro t ht
  exact ⟨ht.1,add_pos_of_nonneg_of_pos hx ht.2.1⟩

def fresh : Law := positiveVolume.withDensity fun x => ENNReal.ofReal (exp (-x))

theorem fresh_offer : Offer fresh := by
  have hm : Measurable (fun x : ℝ => exp (-x)) := measurable_id.neg.exp
  refine ⟨⟨?_⟩,?_,?_⟩
  · rw [fresh,positiveVolume,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
        (Eventually.of_forall fun _ => (exp_pos _).le),integral_exp_neg_Ioi_zero,ENNReal.ofReal_one]
  · exact (withDensity_absolutelyContinuous _ _).ae_le
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ h => (mem_Ioi.mp h).le)
  · rw [fresh, integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply ((integrableOn_exp_mul_Ioi (a := -(1/2)) (by norm_num) 0).const_mul 2).mono'
    · exact (hm.ennreal_ofReal.ennreal_toReal.smul measurable_id).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    dsimp only [id_eq,smul_eq_mul]
    rw [ENNReal.toReal_ofReal (exp_pos _).le,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (exp_pos _).le (mem_Ioi.mp hx).le)]
    calc
      _ ≤ exp (-x) * (2 * exp (x/2)) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (x/2)]) (exp_pos _).le
      _ = _ := by
        rw [mul_left_comm,← exp_add]
        congr 2
        ring

def smooth (μ : Law) (ε : ℝ) :=
  ENNReal.ofReal (1-ε) • perturb μ ε + ENNReal.ofReal ε • fresh

theorem smooth_offer (hμ : Offer μ) (he : ε ∈ Ioo 0 1) : Offer (smooth μ ε) := by
  have hp := perturb_offer hμ he.1
  have := hp.1
  have := fresh_offer.1
  refine ⟨⟨?_⟩,ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure hp.2.1 _,
    Measure.ae_smul_measure fresh_offer.2.1 _⟩,
    (hp.2.2.smul_measure ENNReal.ofReal_ne_top).add_measure
      (fresh_offer.2.2.smul_measure ENNReal.ofReal_ne_top)⟩
  rw [smooth,add_apply,smul_apply,smul_apply,measure_univ,measure_univ,smul_eq_mul,
    smul_eq_mul,mul_one,mul_one,← ENNReal.ofReal_add (sub_nonneg.mpr he.2.le) he.1.le,
    sub_add_cancel,ENNReal.ofReal_one]

theorem smooth_density (hμ : Offer μ) (he : ε ∈ Ioo 0 1) :
    ∃ f : ℝ → ℝ, Measurable f ∧ (∀ x > 0, 0 < f x) ∧
      smooth μ ε = positiveVolume.withDensity (fun x => ENNReal.ofReal (f x)) := by
  have := (perturb_offer hμ he.1).1
  have : SigmaFinite positiveVolume := by unfold positiveVolume; infer_instance
  let d := (perturb μ ε).rnDeriv positiveVolume
  have hd : Measurable d := Measure.measurable_rnDeriv _ _
  have hf : Measurable (fun x : ℝ => ENNReal.ofReal (exp (-x))) :=
    measurable_id.neg.exp.ennreal_ofReal
  let f := fun x => (1-ε)*(d x).toReal + ε*exp (-x)
  have hc : 0 ≤ 1-ε := sub_nonneg.mpr he.2.le
  refine ⟨f, (measurable_const.mul hd.ennreal_toReal).add (measurable_const.mul
    measurable_id.neg.exp),fun x _ => add_pos_of_nonneg_of_pos
      (mul_nonneg hc ENNReal.toReal_nonneg) (mul_pos he.1 (exp_pos _)),?_⟩
  have h1 : positiveVolume.withDensity d = perturb μ ε :=
    Measure.withDensity_rnDeriv_eq _ _ (perturb_ac hμ he.1)
  unfold smooth fresh
  rw [← h1,← withDensity_smul _ hd,← withDensity_smul _ hf,
    ← withDensity_add_left (f := ENNReal.ofReal (1-ε) • d) (measurable_const.smul hd)]
  apply withDensity_congr_ae
  filter_upwards [Measure.rnDeriv_lt_top (perturb μ ε) positiveVolume] with x hx
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,f,ENNReal.ofReal_add
    (mul_nonneg hc ENNReal.toReal_nonneg) (mul_nonneg he.1.le (exp_pos _).le),
    ENNReal.ofReal_mul hc,ENNReal.ofReal_mul he.1.le,ENNReal.ofReal_toReal
      (show d x ≠ ∞ from hx.ne)]

end Sharp.FO.Finish
