module

public import ProphetSecretary.Proofs.Games.TrialRestorePayPoint

/-! Average the conditional lower bound over one restored source. The price
is clamped outside the unit interval only for joint measurability. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Restore
open Game Flow
variable {R F : Game} {B D : ℝ} {σ : Law} [IsFiniteMeasure σ]

private def amountGain (F : Game) (j : ℕ) (σ : Law) (z : Sample × ℝ) :=
  gain σ (F.W j (max 0 (min 1 z.2)) z.1)

private def paidGain (R F : Game) (j : ℕ) (σ : Law) (z : Sample × ℝ) :=
  if R.H j z.2 z.1 then amountGain F j σ z else 0

private lemma unit (t : ℝ) : max 0 (min 1 t) ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

private lemma amount_meas (hf : F.bounded D) (hb : F.bonus = 0)
    (j : ℕ) (hi : Integrable id σ) : Measurable (amountGain F j σ) :=
  (gain_cont σ hi).measurable.comp (measurable_W hf hb j)

omit [IsFiniteMeasure σ] in
private lemma amount_bound (hf : F.bounded D) (hb : F.bonus = 0) (j : ℕ)
    (hi : Integrable id σ) (z : Sample × ℝ) :
    ‖amountGain F j σ z‖ ≤ ∫ x, |x| ∂σ := by
  rw [Real.norm_eq_abs]
  exact Trial.gain_bound hi _ (W_nonneg hf hb j _ (unit _))

private lemma amount_int (hf : F.bounded D) (hb : F.bonus = 0) (j : ℕ)
    (hi : Integrable id σ) : Integrable (amountGain F j σ) (F.sample.prod uniform) := by
  have := sample_prob hf
  exact Integrable.of_bound (amount_meas hf hb j hi).aestronglyMeasurable _
    (Eventually.of_forall (amount_bound hf hb j hi))

private lemma paid_int (hr : R.bounded B) (h0 : R.bonus = 0)
    (hf : F.bounded D) (hb : F.bonus = 0) (j : ℕ) (hi : Integrable id σ) :
    Integrable (paidGain R F j σ) (R.sample.prod uniform) := by
  have := sample_prob hr
  have hm : Measurable (paidGain R F j σ) :=
    (amount_meas hf hb j hi).ite (measurableSet_setOfPred.mpr (measurable_H hr h0 j))
      measurable_const
  refine Integrable.of_bound hm.aestronglyMeasurable (∫ x, |x| ∂σ) ?_
  filter_upwards with z
  unfold paidGain
  split
  · exact amount_bound hf hb j hi z
  · rw [norm_zero]
    exact integral_nonneg fun _ => abs_nonneg _

private lemma total_gain (hf : F.bounded D) (hb : F.bonus = 0) (j : ℕ) (hi : Integrable id σ) :
    (∫ x, (∫ t in (0:ℝ)..1, ∫ w, pos (x-F.W j t w) ∂F.sample) ∂σ) =
      ∫ t, ∫ w, amountGain F j σ (w,t) ∂F.sample ∂uniform := by
  have := sample_prob hf
  let f (z : Sample × ℝ) (x : ℝ) := pos (x-F.W j (max 0 (min 1 z.2)) z.1)
  have he : Integrable (Function.uncurry f) ((F.sample.prod uniform).prod σ) := by
    refine (hi.comp_snd _).mono ?_ ?_
    · exact ((measurable_snd.sub ((measurable_W hf hb j).comp measurable_fst)).max
        measurable_const).aestronglyMeasurable
    filter_upwards with z
    have hu := W_nonneg hf hb j z.1.1 (unit z.1.2)
    change ‖pos (z.2 - _)‖ ≤ ‖z.2‖
    rw [Real.norm_of_nonneg (show 0 ≤ pos _ from le_max_right _ _),Real.norm_eq_abs]
    exact max_le ((sub_le_self _ hu).trans (le_abs_self _)) (abs_nonneg _)
  rw [← integral_prod_symm _ (amount_int hf hb j hi)]
  change _ = ∫ z, ∫ x, f z x ∂σ ∂F.sample.prod uniform
  rw [integral_integral_swap he]
  apply integral_congr_ae
  filter_upwards [he.prod_left_ae] with x hx
  rw [intervalIntegral.integral_of_le zero_le_one,integral_prod_symm (fun z => f z x) hx]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [f,F.W_clamp j _ (Ioc_subset_Icc_self ht)]

private lemma total_paid (hr : R.bounded B) (h0 : R.bonus = 0)
    (hf : F.bounded D) (hb : F.bonus = 0) (j : ℕ) (hi : Integrable id σ) :
    Trial.pay R R F j (gain σ) =
      ∫ t, ∫ w, paidGain R F j σ (w,t) ∂R.sample ∂uniform := by
  have := sample_prob hr
  have hu := paid_int hr h0 hf hb j hi
  rw [← integral_prod_symm _ hu,integral_prod _ hu, Trial.pay]
  refine integral_congr_ae (Eventually.of_forall fun w => integral_congr_ae ?_)
  filter_upwards [show ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioc]
    with t ht
  simp only [paidGain,amountGain,F.W_clamp j w (Ioc_subset_Icc_self ht)]

theorem pay_lower (hr : R.finiteUnit) (hf : F.finiteUnit) (ha : R.active = F.active)
    (j : ℕ) (σ : Law) [IsFiniteMeasure σ] (hi : Integrable id σ) :
    R.expiryProb * (∫ x, (∫ t in (0:ℝ)..1, ∫ w, pos (x-F.W j t w) ∂F.sample) ∂σ) ≤
      Trial.pay R R F j (gain σ) := by
  obtain ⟨B,hR⟩ := hr.1.1
  obtain ⟨D,hF⟩ := hf.1.1
  have h0 := hr.1.2.1
  have hb := hf.1.2.1
  have := sample_prob hR
  have := sample_prob hF
  rw [total_gain hF hb j hi,total_paid hR h0 hF hb j hi,← integral_const_mul]
  refine integral_mono_ae ((amount_int hF hb j hi).integral_prod_right.const_mul _)
    (paid_int hR h0 hF hb j hi).integral_prod_right ?_
  filter_upwards [show ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioc]
    with t ht
  have ht' := Ioc_subset_Icc_self ht
  simp only [paidGain,amountGain,F.W_clamp j _ ht']
  rw [same_price_law hR hF hb j ht' (gain_cont σ hi)]
  apply conditional_bound hR h0 hr.2.2 ha j ht'
    ((gain_cont σ hi).measurable.comp (W_meas_at hF hb j ht')) (K := ∫ x, |x| ∂σ)
  intro w
  exact ⟨integral_nonneg (fun _ => le_max_right _ _),
    (le_abs_self _).trans (Trial.gain_bound hi _ (W_nonneg hF hb j w ht'))⟩

end Sharp.PS.Restore
