module

public import ProphetSecretary.Proofs.Games.Terminal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Select
open Game


/- The unconditional count above a positive threshold in the continuation
game of at.tex:932. Each original label is still pending with probability
1-t. The stream intensity is scaled by the same factor. -/

variable {G : Game} {B z t : ℝ}

def future (G : Game) (t : ℝ) (w : Sample) := G.subset (G.pending w t) (1-t)

theorem future_count (h : G.bounded B) (hz : 0 < z) (ht : t ∈ Icc (0:ℝ) 1) :
    Integrable (fun w => (future G t w).count z) G.sample ∧
    (∫ w, (future G t w).count z ∂G.sample) = (1-t)*G.count z := by
  have := sample_prob h
  let f (i : ℕ) := (if i ∈ G.active then (G.law i).restrict (Ioi 0) else (0 : Law)) (Ioi z)
  let A (i : ℕ) := {w : Sample | t < (w.1 i).1}
  let v (i : ℕ) := (A i).indicator (fun _ => f i)
  have ha (i : ℕ) : MeasurableSet (A i) :=
    measurableSet_lt measurable_const ((measurable_pi_apply i).comp measurable_fst).fst
  have hv (i : ℕ) : Measurable (v i) := measurable_const.indicator (ha i)
  have he (w : Sample) : (future G t w).intensity (Ioi z) =
      ENNReal.ofReal (1-t) * G.ν (Ioi z) + ∑' i, v i w := by
    rw [intensity,add_apply,Measure.sum_apply _ measurableSet_Ioi]
    refine congrArg₂ (· + ·) (by simp [future,Game.subset]) (tsum_congr fun i => ?_)
    by_cases hi : i ∈ G.active <;> by_cases hw : t < (w.1 i).1 <;>
      simp [future,Game.subset,Game.pending,v,A,f,hi,hw]
  have hi : Measurable (fun w => (future G t w).intensity (Ioi z)) := by
    simp_rw [he]
    exact measurable_const.add (Measurable.tsum hv)
  have hw (i : ℕ) : (∫⁻ w, v i w ∂G.sample) = ENNReal.ofReal (1-t) * f i := by
    rw [show v i = _ from rfl,lintegral_indicator_const (ha i)]
    by_cases hi : i ∈ G.active
    · have hp : MeasurePreserving (fun w : Sample => (w.1 i).1) G.sample uniform := by
        have := (h.2.2.1 i hi).1.1
        exact measurePreserving_fst.comp (label_marginal h i hi)
      have hm : G.sample (A i) = uniform (Ioi t) :=
        hp.measure_preimage measurableSet_Ioi.nullMeasurableSet
      rw [hm,uniform,Measure.restrict_apply measurableSet_Ioi,inter_comm,Ioc_inter_Ioi,
        max_eq_right ht.1,Real.volume_Ioc,mul_comm]
    · simp [f,hi]
  have he' : (∫⁻ w, (future G t w).intensity (Ioi z) ∂G.sample) =
      ENNReal.ofReal (1-t)*G.intensity (Ioi z) := by
    simp_rw [he]
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
      lintegral_tsum (fun i => (hv i).aemeasurable)]
    simp_rw [hw]
    rw [ENNReal.tsum_mul_left,← mul_add,intensity,add_apply,Measure.sum_apply _ measurableSet_Ioi]
  have he0 := h.2.2.2.2.2 z hz
  have hc : ∀ᵐ w ∂G.sample, (future G t w).intensity (Ioi z) < ⊤ :=
    .of_forall fun w => (G.intensity_subset (G.pending w t) (s:=1-t)
      ⟨sub_nonneg.mpr ht.2,sub_le_self 1 ht.1⟩ _).trans_lt he0
  have hn := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r:=1-t)) he0.ne
  refine ⟨integrable_toReal_of_lintegral_ne_top hi.aemeasurable (he'.trans_ne hn),?_⟩
  simp only [Game.count,measureReal_def]
  rw [integral_toReal hi.aemeasurable hc,he',ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]

theorem V_upper (h : G.bounded B) (hb : G.bonus = 0) (hz : 0 < z) :
    G.V ≤ G.J + z + B * G.count z := by
  have := sample_prob h
  let A := {w | ∃ e ∈ G.events w, e.1 ≤ 1 ∧ z < amount e}
  let f := A.indicator (fun _ => (1:ℝ))
  have hm : MeasurableSet A := G.measurable_early z 1
  have hf : Integrable f G.sample := (integrable_const _).indicator hm
  have hp : G.sample.real A ≤ G.count z :=
    ENNReal.toReal_mono (h.2.2.2.2.2 z hz).ne
      ((measure_early_le h hz.le 1).trans (mul_le_of_le_one_left' prob_le_one))
  refine csSup_le ⟨_,wait,G.wait_legal,rfl⟩ ?_
  rintro _ ⟨r,hr,rfl⟩
  have hi : Integrable (fun w => G.J + z + B * f w) G.sample :=
    (integrable_const _).add (hf.const_mul _)
  have mp := measurePreserving_snd (μ := uniform) (ν := G.sample)
  have hu : G.value r ≤ ∫ p, G.J + z + B * f p.2 ∂uniform.prod G.sample := by
    refine integral_mono_ae (integrable_score h hr) (hi.comp_snd _) ?_
    filter_upwards [mp.quasiMeasurePreserving.ae (amounts_bounded h),
      mp.quasiMeasurePreserving.ae (times_ae h)] with p ha ht
    have hj := mul_le_of_le_one_right h.2.1 (show elapsed (G.play r p) ≤ 1 from min_le_left _ _)
    have h0 : 0 ≤ B * f p.2 := mul_nonneg h.1 (indicator_nonneg (fun _ _ => zero_le_one) _)
    change G.score (G.play r p) ≤ G.J + z + B * f p.2
    rw [score,hb,zero_mul,add_zero]
    by_cases hx : amount (G.play r p) ≤ z
    · linarith only [hx,hj,h0]
    obtain he|he := G.play_mem_or_expiry r p
    · rw [show f p.2 = 1 from indicator_of_mem
        (show p.2 ∈ A from ⟨_,he,(ht _ he).2,lt_of_not_ge hx⟩) _,mul_one]
      linarith only [ha _ he,hj,hz]
    · exact (hx (by rw [he]; exact hz.le)).elim
  rw [integral_prod _ (hi.comp_snd _)] at hu
  simp only [integral_const,probReal_univ,one_smul] at hu
  rw [integral_add (integrable_const _) (hf.const_mul _),integral_const,probReal_univ,one_smul,
    integral_const_mul,show (∫ w, f w ∂G.sample) = G.sample.real A from integral_indicator_one hm] at hu
  exact hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp h.1))

end Sharp.PS.Select
