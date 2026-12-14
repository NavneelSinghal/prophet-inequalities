module

public import ProphetSecretary.Proofs.Games.TrialCutoffData
public import ProphetSecretary.Proofs.Games.Rate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The integral of the negative log CDF is controlled by the ordinary
label odds and the intensity of the independent stream, as in cap.tex. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Cutoff
open Game

variable {E : Normal} {δ : ℝ}

private theorem log_bound {p q : ℝ} (hq : 0 ≤ q) (hl : q ≤ p) (hp : p < 1) :
    -log (1-q) ≤ q / (1-p) := by
  have hh := sub_pos.mpr (hl.trans_lt hp)
  have he := log_le_sub_one_of_pos (inv_pos.mpr hh)
  rw [log_inv] at he
  refine he.trans (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left hq (sub_pos.mpr hp)
    (sub_le_sub_left hl 1)))
  field_simp
  ring

private theorem log_cdf (h : E.valid) {x : ℝ} (hx : 0 ≤ x) :
    -log (E.F x) ≤ E.G.ν.real (Ioi x) +
      ∑' i : E.ordinary.active, (E.G.law i).real (Ioi x) / (1-E.pᵢ i) := by
  let a := fun i : E.ordinary.active => (E.G.law i).real (Ioi x)
  have hu (i : E.ordinary.active) : a i ≤ E.pᵢ i := by
    have := (h.2.2.2.1.2.2.1 i i.property.1).1.1
    exact measureReal_mono (Ioi_subset_Ioi hx)
  have hp (i : E.ordinary.active) : 0 < 1-a i :=
    sub_pos.mpr ((hu i).trans_lt (labels h i i.property).1)
  have hs : Summable a := Summable.of_nonneg_of_le (fun _ => measureReal_nonneg)
    hu (First.p_sum (unit h) (fun _ hi => hi.1))
  have hl : Summable (fun i => log (1 - a i)) := by
    simpa only [sub_eq_add_neg,Pi.neg_apply] using Real.summable_log_one_add_of_summable hs.neg
  have hv : IsFiniteMeasure E.ordinary.ν := ⟨(First.stream_pos (unit h)).1⟩
  have he : E.F x = (∏' i, (1-a i)) * exp (-E.G.ν.real (Ioi x)) :=
    maximum_cdf (G := E.ordinary) (bounded_without h.2.2.2.1 1) hx
  rw [he,← Real.rexp_tsum_eq_tprod hp hl,← exp_add,log_exp,neg_add,neg_neg,add_comm,← tsum_neg]
  have ht : Summable (fun i : E.ordinary.active => a i / (1-E.pᵢ i)) :=
    Summable.of_nonneg_of_le
      (fun i => div_nonneg measureReal_nonneg (sub_nonneg.mpr (labels h i i.property).1.le))
      (fun i => div_le_div_of_nonneg_right (hu i) (sub_nonneg.mpr (labels h i i.property).1.le))
      (First.odds_sum (unit h) (fun _ hi => hi.1) (labels h))
  exact add_le_add le_rfl (hl.neg.tsum_le_tsum (fun i =>
    log_bound measureReal_nonneg (hu i) (labels h i i.property).1) ht)

private def tail (μ : Law) (d : ℝ) :=
  (Ioi d).indicator (fun z => μ.real (Ioi z))

private theorem tail_int (μ : Law) [IsFiniteMeasure μ] (d V : ℝ) :
    Integrable (tail μ d) (volume.restrict (Ioc 0 V)) := by
  have hm : Antitone (fun x => μ.real (Ioi x)) :=
    fun _ _ he => measureReal_mono (Ioi_subset_Ioi he)
  apply Integrable.indicator _ measurableSet_Ioi
  refine Integrable.of_bound hm.measurable.aestronglyMeasurable (μ.real univ) ?_
  exact .of_forall fun x => by
    rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_mono (subset_univ _)

private theorem tail_eq {μ : Law} [IsFiniteMeasure μ] {V d : ℝ} (hb : ∀ᵐ x ∂μ, x ≤ V)
    (hd : 0 ≤ d) : (∫ t in Ioc (0:ℝ) V, tail μ d t) = ∫ x, max (x-d) 0 ∂μ := by
  let f (z : ℝ × ℝ) : ℝ := ind (d < z.2 ∧ z.2 < z.1)
  have hi : Integrable f (μ.prod (volume.restrict (Ioc 0 V))) := by
    refine Integrable.of_bound ?_ 1 ?_
    · exact (Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst)) measurable_const
          measurable_const).aestronglyMeasurable
    · filter_upwards with z
      unfold f ind
      split <;> simp
  have he : (∫ x, max (x-d) 0 ∂μ) = ∫ x, ∫ t in Ioc (0:ℝ) V, f (x,t) ∂volume ∂μ := by
    apply integral_congr_ae
    filter_upwards [hb] with x hx
    have hh : (fun t => f (x,t)) = (Ioo d x).indicator (1 : ℝ → ℝ) := by
      ext t; simp [f,ind,indicator]
    rw [hh,integral_indicator_one measurableSet_Ioo,measureReal_restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr (show Ioo d x ⊆ Ioc (0:ℝ) V from fun _ ht =>
        ⟨hd.trans_lt ht.1,ht.2.le.trans hx⟩),Real.volume_real_Ioo]

  rw [he,integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with t
  unfold tail
  by_cases ht : d < t
  · have hh : (fun x => f (x,t)) = (Ioi t).indicator (1 : ℝ → ℝ) := by
      ext x; simp [f,ind,ht,indicator]
    rw [hh,integral_indicator_one measurableSet_Ioi,indicator_of_mem ht]
  · simp [indicator,ht,f,ind]


private def part (E : Normal) (i : E.ordinary.active) (t : ℝ) :=
  tail (E.G.law i) E.d t / (1-E.pᵢ i)

private theorem part_eq (h : E.valid) (i : E.ordinary.active) :
    (∫ t in Ioc (0:ℝ) E.G.V, part E i t) = E.odds i * (E.mean i-E.d) := by
  obtain ⟨ho,hu⟩ := h.2.2.2.1.2.2.1 i i.property.1
  have := ho.1
  have he : (∫ x, max (x-E.d) 0 ∂E.G.law i) = ∫ x in Ioi 0, x-E.d ∂E.G.law i := by
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [(labels h i i.property).2] with x hx
    by_cases hz : 0 < x
    · rw [indicator_of_mem hz,max_eq_left (sub_nonneg.mpr (hx.resolve_left hz.ne'))]
    rw [indicator_of_notMem hz,max_eq_right (sub_nonpos.mpr
      (le_trans (le_of_not_gt hz) (d_pos h).le))]
  unfold part
  rw [integral_div,tail_eq hu (d_pos h).le,he,Normal.odds,div_mul_eq_mul_div]
  by_cases hp : E.pᵢ i = 0
  · have hm := (measureReal_eq_zero_iff (measure_ne_top (E.G.law i) (Ioi 0))).mp hp
    rw [hp,zero_mul,Measure.restrict_eq_zero.mpr hm,integral_zero_measure]
  have hid : Integrable (fun x => x) (E.G.law i) := ho.2.2
  have he' : (∫ x in Ioi 0, x ∂E.G.law i) = ∫ x, x ∂E.G.law i := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [ho.2.1] with x hx
    exact fun hn => le_antisymm (le_of_not_gt hn) hx
  rw [integral_sub hid.integrableOn (integrable_const _),he',setIntegral_const,smul_eq_mul,
    Normal.mean,mul_sub,mul_div_cancel₀ _ hp]
  rfl

private theorem part_sum (h : E.valid) :
    Integrable (fun t => ∑' i, part E i t) (volume.restrict (Ioc 0 E.G.V)) ∧
    (∫ t in Ioc (0:ℝ) E.G.V, ∑' i, part E i t) =
       ∑' i : E.ordinary.active, E.odds i * (E.mean i-E.d) := by
  have hi (i : E.ordinary.active) : IsProbabilityMeasure (E.G.law i) :=
    (h.2.2.2.1.2.2.1 i i.property.1).1.1
  have ht (i : E.ordinary.active) : Integrable (part E i) (volume.restrict (Ioc 0 E.G.V)) := by
    have := hi i
    exact (tail_int (E.G.law i) E.d E.G.V).div_const _
  have hn (i : E.ordinary.active) (t : ℝ) : 0 ≤ part E i t :=
    div_nonneg (indicator_nonneg (fun _ _ => measureReal_nonneg) _)
      (sub_nonneg.mpr (labels h i i.property).1.le)
  have ha := First.odds_sum (S := E.ordinary.active) (unit h) (fun _ hi => hi.1) (labels h)
  constructor
  · have hm (i : E.ordinary.active) : Measurable (part E i) := by
      have := hi i
      have hm : Antitone (fun x => (E.G.law i).real (Ioi x)) :=
        fun _ _ he => measureReal_mono (Ioi_subset_Ioi he)
      exact (hm.measurable.indicator measurableSet_Ioi).div_const _
    refine Integrable.of_bound (Measurable.tsum hm).aestronglyMeasurable
      (∑' i : E.ordinary.active, E.odds i) ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (tsum_nonneg fun i => hn i t)]
    have hb (i : E.ordinary.active) : part E i t ≤ E.odds i := by
      have := hi i
      refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr (labels h i i.property).1.le)
      unfold tail
      by_cases hd : E.d < t
      · rw [indicator_of_mem hd]
        exact measureReal_mono (Ioi_subset_Ioi ((d_pos h).trans hd).le)
      rw [indicator_of_notMem hd]
      exact measureReal_nonneg
    exact (Summable.of_nonneg_of_le (fun i => hn i t) hb ha).tsum_le_tsum hb ha
  · have hs : Summable (fun i => ∫ t in Ioc (0:ℝ) E.G.V, ‖part E i t‖) := by
      simp_rw [Real.norm_of_nonneg (hn _ _),part_eq h]
      exact Summable.of_nonneg_of_le
        (fun i => (First.coeff_bounds h.2.2.2.1 i.property.1 (d_pos h).le (labels h _ i.property)).1)
        (fun i => (First.coeff_bounds h.2.2.2.1 i.property.1 (d_pos h).le (labels h _ i.property)).2)
        (ha.mul_right E.G.V)
    rw [← integral_tsum_of_summable_integral_norm ht hs]
    exact tsum_congr (part_eq h)

private theorem KO_le (h : E.valid) :
    E.KO ≤ E.rate * E.d + (∫ y, y-E.d ∂E.G.ν) +
      ∑' i : E.ordinary.active, E.odds i * (E.mean i-E.d) := by
  have hm : IsFiniteMeasure E.G.ν := ⟨(First.stream_pos (unit h)).1⟩
  have ho : E.ordinary.bounded E.G.V := bounded_without h.2.2.2.1 1
  have := sample_prob ho
  have hq : E.q ∈ Ioo 0 1 := h.2.2.2.2.2.2.2.2.2.2.1
  have hr : 0 ≤ E.rate := neg_nonneg.mpr (log_nonpos hq.1.le hq.2.le)
  let a := (Iic E.d).indicator (fun _ => E.rate)
  let μ := volume.restrict (Ioc (0:ℝ) E.G.V)
  have hi : Integrable a μ := (integrable_const _).indicator measurableSet_Iic
  have ha : (∫ t, a t ∂μ) ≤ E.rate * E.d := by
    unfold a μ
    rw [integral_indicator_const _ measurableSet_Iic,measureReal_restrict_apply measurableSet_Iic,
      inter_comm,Ioc_inter_Iic,Real.volume_real_Ioc,sub_zero,smul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (max_le inf_le_right (d_pos h).le) hr
  have ht := tail_int E.G.ν E.d E.G.V
  have he : (∫ t, tail E.G.ν E.d t ∂μ) = ∫ y, y-E.d ∂E.G.ν := by
    rw [tail_eq ((h.2.2.2.1.2.2.2.1).mono fun _ hy => hy.2) (d_pos h).le]
    exact integral_congr_ae ((marks h).mono fun _ hy => max_eq_left (sub_nonneg.mpr hy))
  obtain ⟨hp,hs⟩ := part_sum h
  rw [Normal.KO,intervalIntegral.integral_of_le h.2.2.2.1.1,← he,← hs]
  refine le_trans ?_ (add_le_add (add_le_add ha le_rfl) le_rfl)
  have hia : Integrable (fun t => a t + tail E.G.ν E.d t) μ := hi.add ht
  rw [← integral_add hi ht,← integral_add hia hp]
  refine integral_mono_of_nonneg (.of_forall fun x => neg_nonneg.mpr
    (log_nonpos measureReal_nonneg (ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simp; exact prob_le_one)))) (hia.add hp) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
  change -log (E.F t) ≤ a t + tail E.G.ν E.d t + ∑' i, part E i t
  by_cases hd : E.d < t
  · simpa only [a,part,tail,indicator_of_mem (show t ∈ Ioi E.d from hd),
      indicator_of_notMem (show t ∉ Iic E.d from not_le.mpr hd),zero_add] using
      log_cdf h ht'.1.le
  · have hqf : E.q ≤ E.F t := by
      unfold Normal.q Normal.F prob
      exact measureReal_mono (fun w hw => le_trans (le_of_eq hw) ht'.1.le)
    simp only [a,part,tail,indicator_of_notMem (show t ∉ Ioi E.d from hd),
      indicator_of_mem (show t ∈ Iic E.d from le_of_not_gt hd),zero_div,tsum_zero,add_zero]
    exact neg_le_neg (log_le_log hq.1 hqf)

theorem total (h : E.valid) (hδ : δ ∈ Icc 0 (min E.d (1/2)))
    (hK : δ + E.rate*(E.d+δ)/2 ≤ E.KO) :
    δ ≤ stream E δ + ∑' i : E.ordinary.active, weight E δ i := by
  have hm : IsFiniteMeasure E.G.ν := ⟨(First.stream_pos (unit h)).1⟩
  have hq : E.F 0 = E.q := by
    unfold Normal.F Normal.q
    congr 1
    funext w
    exact propext ⟨fun hh => le_antisymm hh (E.ordinary.M_nonneg w),le_of_eq⟩
  have hr : E.rate ≤ E.γ + ∑' i : E.ordinary.active, E.odds i := by
    rw [Normal.rate,← hq]
    exact (log_cdf h le_rfl).trans (add_le_add (measureReal_mono (subset_univ _)) le_rfl)
  have ha := First.odds_sum (S := E.ordinary.active) (unit h) (fun _ hi => hi.1) (labels h)
  have he : Summable (fun i : E.ordinary.active => E.odds i * (E.mean i - E.d)) :=
    Summable.of_nonneg_of_le
      (fun i => (First.coeff_bounds h.2.2.2.1 i.property.1 (d_pos h).le (labels h _ i.property)).1)
      (fun i => (First.coeff_bounds h.2.2.2.1 i.property.1 (d_pos h).le (labels h _ i.property)).2)
      (ha.mul_right E.G.V)
  have hmul := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr (le_min_iff.mp hδ.2).1)
  unfold stream weight
  rw [he.tsum_add ((ha.mul_right (E.d-δ)).div_const 2),tsum_div_const,tsum_mul_right]
  linarith only [hK,KO_le h,hmul]

end Sharp.PS.Cutoff
