module

public import ProphetSecretary.Proofs.Games.Early
public import ProphetSecretary.Proofs.Games.Play
import Mathlib.MeasureTheory.Integral.Layercake

/-! A continuation value is bounded by the running reward plus the expected sum of marks. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud

namespace Sharp.PS.Small
open Game

variable {G : Game} {B : ℝ}

private theorem prophet_upper (h : G.bounded B) (hb : G.bonus = 0) : G.V ≤ G.P := by
  have := sample_prob h
  have hi := (integrable_const G.J).add ((integrable_M h).comp_snd uniform)
  have he : G.P = ∫ z, G.J + G.M z.2 ∂uniform.prod G.sample := by
    rw [integral_add (integrable_const _) ((integrable_M h).comp_snd _),integral_const,
      integral_fun_snd,probReal_univ,probReal_univ,one_smul,one_smul]
    rfl
  rw [he]
  refine csSup_le ⟨_,wait,G.wait_legal,rfl⟩ ?_
  rintro _ ⟨r,hr,rfl⟩
  apply integral_mono_ae (integrable_score h hr) hi
  filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae (amounts_bounded h)] with z hz
  have hm : amount (G.play r z) ≤ G.M z.2 := by
    obtain hp|hp := G.play_mem_or_expiry r z
    · have hB : BddAbove (insert 0 (amount '' G.events z.2)) := by
        refine ⟨B,?_⟩
        rintro _ (rfl|⟨e,he,rfl⟩)
        · exact h.1
        · exact hz e he
      exact le_csSup hB (Or.inr ⟨_,hp,rfl⟩)
    · rw [hp]
      exact G.M_nonneg _
  change G.score (G.play r z) ≤ G.J + G.M z.2
  rw [score,hb,zero_mul,add_zero,add_comm]
  exact add_le_add (mul_le_of_le_one_right h.2.1 (min_le_left _ _)) hm

private theorem max_layer (h : G.bounded B) :
    ENNReal.ofReal (∫ w, G.M w ∂G.sample) ≤ ∫⁻ t in Ioi 0, G.intensity (Ioi t) := by
  have hn : 0 ≤ᵐ[G.sample] G.M := .of_forall G.M_nonneg
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_M h) hn,
    lintegral_eq_lintegral_meas_lt G.sample hn G.measurable_M.aemeasurable]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  refine le_trans (measure_mono_ae ?_)
    ((measure_early_le h (le_of_lt ht) 1).trans (mul_le_of_le_one_left' prob_le_one))
  filter_upwards [times_ae h] with w hw hmax
  by_contra hn
  exact (not_le_of_gt hmax) (M_le_of_forall (le_of_lt ht)
    (fun e he => le_of_not_gt fun hgt => hn ⟨e,he,(hw e he).2,hgt⟩))

private theorem tail_int {μ : Law} (hi : Integrable id μ) (hn : 0 ≤ᵐ[μ] (id : ℝ → ℝ)) :
    (∫⁻ t in Ioi 0, μ (Ioi t)) = ENNReal.ofReal (∫ x, x ∂μ) :=
  (lintegral_eq_lintegral_meas_lt μ hn measurable_id.aemeasurable).symm.trans
    (ofReal_integral_eq_lintegral_ofReal hi hn).symm

private theorem tail_eq (G : Game) (S : Set ℕ) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    (G.subset S s).intensity (Ioi t) = ENNReal.ofReal s * G.ν (Ioi t) +
      ∑' i : G.active, (if (i : ℕ) ∈ S then G.law i else (0 : Law)) (Ioi t) := by
  rw [intensity,add_apply,Measure.sum_apply _ measurableSet_Ioi,
    tsum_subtype G.active (fun i => (if i ∈ S then G.law i else (0 : Law)) (Ioi t))]
  refine congrArg₂ (· + ·) rfl (tsum_congr fun i => ?_)
  by_cases hi : i ∈ G.active <;> by_cases hs : i ∈ S <;>
    simp [Game.subset,hi,hs,Measure.restrict_apply measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi ht.le)]

theorem upper (h : G.Enlarged) (hs : Summable (fun i : G.active => ∫ x, x ∂G.law i))
    (hi : Integrable id G.ν) (S : Set ℕ) {s : ℝ} (ht : s ∈ Icc (0:ℝ) 1) :
    G.v S s ≤ s*G.K₀ + ∑' i : G.active, if (i : ℕ) ∈ S then (∫ x, x ∂G.law i) else 0 := by
  obtain ⟨⟨B,hb⟩,h0,_⟩ := h
  have hu := bounded_subset hb S ht
  refine (prophet_upper hu h0).trans ?_
  rw [P,K₀,mul_add,add_assoc]
  refine add_le_add le_rfl ?_
  let f (i : G.active) := if (i : ℕ) ∈ S then (∫ x, x ∂G.law i) else 0
  let μ (i : G.active) := if (i : ℕ) ∈ S then G.law i else (0 : Law)
  have hm (ν : Law) : Measurable (fun t => ν (Ioi t)) :=
    Antitone.measurable fun _ _ hab => measure_mono (Ioi_subset_Ioi hab)
  have hn : 0 ≤ᵐ[G.ν] (id : ℝ → ℝ) := hb.2.2.2.1.mono fun _ hx => hx.1
  have hν : 0 ≤ s * ∫ x, x ∂G.ν := mul_nonneg ht.1 (integral_nonneg_of_ae hn)
  have hf (i : G.active) : 0 ≤ f i := by
    unfold f
    split
    · exact integral_nonneg_of_ae (hb.2.2.1 i i.2).1.2.1
    · exact le_rfl
  have hsum : Summable f := hs.indicator {i : G.active | (i : ℕ) ∈ S}
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg hν (tsum_nonneg hf))).mp
  refine (max_layer hu).trans_eq ?_
  calc
    _ = ∫⁻ t in Ioi 0, ENNReal.ofReal s * G.ν (Ioi t) + ∑' i : G.active, μ i (Ioi t) :=
      setLIntegral_congr_fun measurableSet_Ioi (fun _ ht => tail_eq G S s ht)
    _ = _ := by
      have hc : Measurable (fun t => ENNReal.ofReal s * G.ν (Ioi t)) :=
        measurable_const.mul (hm G.ν)
      rw [lintegral_add_left hc,lintegral_const_mul _ (hm _),
        lintegral_tsum (fun i => (hm (μ i)).aemeasurable),tail_int hi hn,
        ENNReal.ofReal_add hν (tsum_nonneg hf),ENNReal.ofReal_mul ht.1,
        ENNReal.ofReal_tsum_of_nonneg hf hsum]
      refine congrArg (_ + ·) (tsum_congr fun i => ?_)
      by_cases hi : (i : ℕ) ∈ S
      · simp only [μ,f,ite_eq_left hi]
        exact tail_int (hb.2.2.1 i i.2).1.2.2 (hb.2.2.1 i i.2).1.2.1
      · simp [μ,f,hi]

end Sharp.PS.Small
