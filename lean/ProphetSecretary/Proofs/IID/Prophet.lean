module

public import ProphetSecretary.Proofs.IID.Insertion
public import ProphetSecretary.Proofs.Games.SlotsMaximum
import Mathlib.Tactic.Linarith
public import ProphetSecretary.Companion

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.IID

open PS.Slots

open Cloud

namespace Restricted

variable (d : ℝ) (ν : Law) [IsFiniteMeasure ν]

scoped instance clocks (i : ℕ) : IsProbabilityMeasure ((restricted d ν).clocks i) := by
  unfold Game.clocks restricted
  simp only
  split_ifs <;> infer_instance
scoped instance batches (i : ℕ) : IsProbabilityMeasure ((restricted d ν).batches i) :=
  Cloud.batch_prob (ν.restrict (band i))
scoped instance sample : IsProbabilityMeasure (restricted d ν).sample := by
  change IsProbabilityMeasure ((Measure.infinitePi (restricted d ν).clocks).prod
    (Measure.infinitePi (restricted d ν).batches))
  infer_instance

theorem batch_proj (k : ℕ) :
    MeasurePreserving (fun ω : Sample => ω.2 k)
      (restricted d ν).sample (batchLaw (ν.restrict (band k))) :=
  (measurePreserving_eval_infinitePi (restricted d ν).batches k).comp
    (measurePreserving_snd (μ := Measure.infinitePi (restricted d ν).clocks))

theorem amount_zero : ∀ᵐ ω ∂(restricted d ν).sample, (ω.1 0).2 = d := by
  have hp := (measurePreserving_eval_infinitePi (restricted d ν).clocks 0).comp
    (measurePreserving_fst (ν := Measure.infinitePi (restricted d ν).batches))
  rw [show (restricted d ν).clocks 0 = uniform.prod (Measure.dirac d)
    by simp [Game.clocks, restricted]] at hp
  exact (measurePreserving_snd.comp hp).quasiMeasurePreserving.ae
    (show ∀ᵐ x ∂Measure.dirac d, x = d by simp)

/-- The amount law may be unbounded. Only band one can exceed one and its
Poisson sample is finite, so the set of realized amounts is bounded a.s. -/
theorem amounts_bdd :
    ∀ᵐ ω ∂(restricted d ν).sample, BddAbove (insert 0 (amount '' (restricted d ν).events ω)) := by
  have hh (k : ℕ) : ∀ᵐ ω ∂(restricted d ν).sample, k ≠ 1 → batchMax (ω.2 k) ≤ 1 := by
    by_cases hk : k = 1
    · exact .of_forall fun _ h => (h hk).elim
    have he : ν.restrict (band k) (Ioi 1) = 0 := by
      rw [Measure.restrict_apply measurableSet_Ioi,
        show Ioi (1:ℝ) ∩ band k = ∅ from disjoint_iff_inter_eq_empty.mp (Game.band_disjoint
          (show (1:ℕ) ≠ k from Ne.symm hk)), measure_empty]
    have hm : MeasurePreserving batchMax (batchLaw (ν.restrict (band k)))
        (maxLaw (ν.restrict (band k))) := ⟨measurable_batchMax,rfl⟩
    have ht : ∀ᵐ x ∂maxLaw (ν.restrict (band k)), x ≤ 1 := by
      rw [ae_iff]
      change maxLaw _ (Iic 1)ᶜ = 0
      rw [prob_compl_eq_zero_iff measurableSet_Iic, maxLaw_Iic _ zero_le_one]
      simp [Measure.real, he]
    exact ((hm.comp (batch_proj d ν k)).quasiMeasurePreserving.ae ht).mono fun _ h _ => h
  filter_upwards [ae_all_iff.mpr hh, amount_zero d ν] with ω hb hd
  refine ⟨max d (max 1 (batchMax (ω.2 1))), ?_⟩
  rintro _ (rfl | ⟨e,he,rfl⟩)
  · exact le_max_of_le_right (le_max_of_le_left zero_le_one)
  obtain ⟨t,ht,rfl⟩ := Game.mem_events.mp he
  rcases t with i | ⟨k,j⟩
  · have hi : i = 0 := ht
    subst i
    exact le_max_of_le_left hd.le
  · refine le_max_of_le_right ?_
    have hk : batchMax (ω.2 k) ≤ max 1 (batchMax (ω.2 1)) := by
      by_cases h : k = 1
      · rw [h]; exact le_max_right _ _
      · exact le_max_of_le_left (hb k h)
    exact ((batchMax_le_iff _ _).mp hk).2 j ht

theorem M_cdf (x : ℝ) (hd : 0 ≤ d) :
    (restricted d ν).sample.map (restricted d ν).M (Iic x) =
      if x < d then 0 else ENNReal.ofReal (exp (-ν.real (Ioi x))) := by
  let G := restricted d ν
  let D := univ.pi (fun _ : ℕ => batchMax ⁻¹' Iic x)
  have he : G.M ⁻¹' Iic x =ᵐ[G.sample] univ ×ˢ (if x < d then ∅ else D) := by
    filter_upwards [amounts_bdd d ν, amount_zero d ν] with ω hb hω
    have hf (hm : G.M ω ≤ x) (e : Event) (he : e ∈ G.events ω) : amount e ≤ x :=
      (le_csSup hb (Or.inr ⟨e,he,rfl⟩)).trans hm
    have hdx (hm : G.M ω ≤ x) : d ≤ x :=
      hω.ge.trans (hf hm _ (Game.mem_events.mpr ⟨.inl 0,rfl,rfl⟩))
    split_ifs with h
    · exact iff_of_false (fun hm => h.not_ge (hdx hm)) (fun h => h.2)
    · have hx := hd.trans (le_of_not_gt h)
      constructor
      · exact fun hm => ⟨trivial, fun k _ => (batchMax_le_iff _ _).mpr ⟨hx,fun j hj =>
          hf hm _ (Game.mem_events.mpr ⟨.inr (k,j),hj,rfl⟩)⟩⟩
      · rintro ⟨_,hs⟩
        apply Game.M_le_of_forall hx
        intro e he
        obtain ⟨t,ht,rfl⟩ := Game.mem_events.mp he
        rcases t with i | ⟨k,j⟩
        · have hi : i = 0 := ht
          subst i
          exact hω.le.trans (le_of_not_gt h)
        · exact ((batchMax_le_iff _ _).mp (hs k trivial)).2 j ht
  rw [Measure.map_apply G.measurable_M measurableSet_Iic, measure_congr he]
  change ((Measure.infinitePi G.clocks).prod (Measure.infinitePi G.batches))
    (univ ×ˢ (if x < d then ∅ else D)) = _
  rw [Measure.prod_prod, measure_univ, one_mul]
  split_ifs with h
  · exact measure_empty
  · have hx := hd.trans (le_of_not_gt h)
    rw [Measure.infinitePi_pi_univ _ (t:=fun _ => batchMax ⁻¹' Iic x)
      (fun _ => measurable_batchMax measurableSet_Iic),
      ← maxLaw_Iic _ hx, ← (band_hasProd ν hx).tprod_eq]
    refine tprod_congr fun k => ?_
    change _ = (batchLaw (ν.restrict (band k))).map batchMax (Iic x)
    rw [Measure.map_apply measurable_batchMax measurableSet_Iic]
    rfl
end Restricted


open Restricted

theorem reduce_P {d : ℝ} {ν : Law} (h : poissonInput d ν) :
    (restricted d (ν.restrict (Ioi d))).P = (restricted d ν).P := by
  let : IsFiniteMeasure ν := ⟨h.2.2.1⟩
  let G := restricted d ν
  let F := restricted d (ν.restrict (Ioi d))
  have he : F.sample.map F.M = G.sample.map G.M := by
    apply Measure.ext_of_Iic
    intro x
    rw [M_cdf _ _ _ h.1, M_cdf _ _ _ h.1]
    split_ifs with hx
    · rfl
    · rw [Measure.real, Measure.restrict_apply measurableSet_Ioi,
        inter_eq_left.mpr (Ioi_subset_Ioi (le_of_not_gt hx))]
      rfl
  change 0 + (∫ w, id (F.M w) ∂F.sample) = 0 + ∫ w, id (G.M w) ∂G.sample
  rw [← integral_map F.measurable_M.aemeasurable (f:=id) measurable_id.aestronglyMeasurable,
    ← integral_map G.measurable_M.aemeasurable (f:=id) measurable_id.aestronglyMeasurable, he]


namespace Ranked

variable (I : Ranked)

scoped instance finite_ν : IsFiniteMeasure I.ν := by unfold ν; infer_instance

scoped instance ranks_null : NullSingletonClass I.ranks := by unfold ranks; infer_instance

theorem ranks_ae : ∀ᵐ v ∂I.ranks, v ∈ Ioo (0:ℝ) I.rate := ae_restrict_mem measurableSet_Ioo

theorem ranks_total : I.ranks.real univ = I.rate := by
  simp [ranks, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal I.hr.le]

theorem restrict_ranks {v : ℝ} (hv : v ≤ I.rate) :
    I.ranks.restrict (Ioo 0 v) = volume.restrict (Ioo 0 v) :=
  Measure.restrict_restrict_of_subset (Ioo_subset_Ioo le_rfl hv)

/-- Superlevel ranks form an initial interval, up to the single possible
boundary point. -/
theorem rank_interval (z : ℝ) :
    ∃ a ∈ Icc (0:ℝ) I.rate, I.x ⁻¹' Ioi z =ᵐ[I.ranks] Ioo 0 a := by
  let S := insert 0 ((I.x ⁻¹' Ioi z) ∩ Ioo (0:ℝ) I.rate)
  have h : ∀ y ∈ S, y ≤ I.rate := by
    rintro y (rfl | hy)
    · exact I.hr.le
    · exact hy.2.2.le
  let a := sSup S
  have hb : BddAbove S := ⟨_,h⟩
  have hn : S.Nonempty := insert_nonempty _ _
  refine ⟨a,⟨le_csSup hb (mem_insert _ _), csSup_le hn h⟩,?_⟩
  have ha : ∀ᵐ v ∂I.ranks, v ≠ a := by simp [ae_iff]
  filter_upwards [I.ranks_ae, ha] with v hv hne
  constructor
  · intro hx
    exact ⟨hv.1, lt_of_le_of_ne (le_csSup hb (Or.inr ⟨hx,hv⟩)) hne⟩
  · intro hx
    obtain ⟨w, hw, hvw⟩ := exists_lt_of_lt_csSup hn hx.2
    rcases hw with rfl | ⟨hw, hw'⟩
    · exact (hv.1.not_ge hvw.le).elim
    · exact lt_of_lt_of_le hw (I.anti hv hw' hvw.le)

def win (v : ℝ) := exp (-v)

theorem win_measurable : Measurable win := by unfold win; fun_prop

theorem win_nonneg (v : ℝ) : 0 ≤ win v := (exp_pos _).le

theorem win_bound : ∀ᵐ v ∂I.ranks, ‖win v‖ ≤ 1 := by
  filter_upwards [I.ranks_ae] with v hv
  rw [Real.norm_eq_abs, abs_of_nonneg (win_nonneg v)]
  exact exp_le_one_iff.mpr (neg_nonpos.mpr hv.1.le)

theorem win_integrable : Integrable win I.ranks :=
  Integrable.of_bound win_measurable.aestronglyMeasurable 1 I.win_bound

theorem win_weight_integrable : Integrable (fun v => win v * I.x v) I.ranks :=
  (show Integrable I.x I.ranks from I.finite).bdd_mul
    win_measurable.aestronglyMeasurable I.win_bound

theorem win_cumulative {v : ℝ} (hv : v ∈ Icc (0:ℝ) I.rate) :
    (∫ z in Ioo 0 v, win z ∂I.ranks) = 1 - exp (-v) := by
  unfold win
  rw [I.restrict_ranks hv.2, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hv.1, intervalIntegral.integral_comp_neg,
    integral_exp, neg_zero, exp_zero]

theorem win_total : (∫ z, win z ∂I.ranks) = 1 - exp (-I.rate) := by
  have h := I.win_cumulative ⟨I.hr.le, le_rfl⟩
  rwa [Measure.restrict_eq_self_of_ae_mem I.ranks_ae] at h

def weighted (w : ℝ → ℝ) := I.ranks.withDensity (fun v => ENNReal.ofReal (w v))

theorem weighted_apply {w : ℝ → ℝ} (hw : Integrable w I.ranks) (hn : ∀ v, 0 ≤ w v)
    {A : Set ℝ} (hA : MeasurableSet A) :
    I.weighted w A = ENNReal.ofReal (∫ v in A, w v ∂I.ranks) := by
  rw [weighted, withDensity_apply _ hA]
  exact (ofReal_integral_eq_lintegral_ofReal hw.integrableOn (.of_forall hn)).symm

theorem weighted_real {w : ℝ → ℝ} (hw : Integrable w I.ranks) (hn : ∀ v, 0 ≤ w v)
    {A : Set ℝ} (hA : MeasurableSet A) :
    (I.weighted w).real A = ∫ v in A, w v ∂I.ranks := by
  rw [Measure.real, I.weighted_apply hw hn hA,
    ENNReal.toReal_ofReal (integral_nonneg hn)]

scoped instance finite_win : IsFiniteMeasure (I.weighted win) := by
  constructor
  rw [I.weighted_apply I.win_integrable win_nonneg MeasurableSet.univ]
  exact ENNReal.ofReal_lt_top

theorem tail_rate {z a : ℝ} (ha : a ∈ Icc (0:ℝ) I.rate)
    (he : I.x ⁻¹' Ioi z =ᵐ[I.ranks] Ioo 0 a) : I.ν.real (Ioi z) = a := by
  rw [Measure.real, ν, Measure.map_apply I.measurable measurableSet_Ioi, measure_congr he,
    ← Measure.restrict_apply_univ, I.restrict_ranks ha.2, Measure.restrict_apply_univ,
    Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ha.1]


theorem win_tail (z : ℝ) :
    ((I.weighted win).map I.x).real (Ioi z) = 1 - exp (-I.ν.real (Ioi z)) := by
  obtain ⟨a,ha,he⟩ := I.rank_interval z
  rw [Measure.real, Measure.map_apply I.measurable measurableSet_Ioi, I.tail_rate ha he]
  change (I.weighted win).real (I.x ⁻¹' Ioi z) = _
  rw [I.weighted_real I.win_integrable win_nonneg (I.measurable measurableSet_Ioi),
    setIntegral_congr_set he, I.win_cumulative ha]

theorem win_mass :
    ((I.weighted win).map I.x).real univ = 1 - exp (-I.rate) := by
  rw [Measure.real, Measure.map_apply I.measurable MeasurableSet.univ, preimage_univ]
  change (I.weighted win).real univ = _
  rw [I.weighted_real I.win_integrable win_nonneg MeasurableSet.univ,
    setIntegral_univ, I.win_total]

theorem low_tail {z : ℝ} (hz : z < I.d) : I.ν.real (Ioi z) = I.rate := by
  rw [Measure.real, ν, Measure.map_apply I.measurable measurableSet_Ioi]
  have ha : I.x ⁻¹' Ioi z =ᵐ[I.ranks] univ := by
    filter_upwards [I.higher] with v hv
    exact iff_of_true (hz.trans hv) trivial
  rw [measure_congr ha]
  exact I.ranks_total

scoped instance game_prob : IsProbabilityMeasure I.game.sample := Restricted.sample _ _

theorem prophet_distribution :
    I.game.sample.map I.game.M =
    ENNReal.ofReal (exp (-I.rate)) • Measure.dirac I.d + (I.weighted win).map I.x := by
  have := (Measure.isProbabilityMeasure_map_iff I.game.measurable_M.aemeasurable).mpr I.game_prob
  apply Measure.ext_of_Iic
  intro z
  rw [game, M_cdf _ _ _ I.hd]
  have hr : ((I.weighted win).map I.x).real (Iic z) =
      (1 - exp (-I.rate)) - (1 - exp (-I.ν.real (Ioi z))) := by
    rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, win_tail, win_mass]
  apply (ENNReal.toReal_eq_toReal_iff' (by split_ifs <;> simp) (by
    rw [add_apply, smul_apply, smul_eq_mul]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
      measure_ne_top _ _⟩)).mp
  rw [add_apply, smul_apply, smul_eq_mul, ENNReal.toReal_add (by finiteness)
    (measure_ne_top _ _), ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le,
    Measure.dirac_apply' _ measurableSet_Iic]
  split_ifs with h
  · rw [indicator_of_notMem (show I.d ∉ Iic z from h.not_ge)]
    rw [I.low_tail h] at hr
    simp [Measure.real] at hr
    simpa using hr.symm
  · rw [indicator_of_mem (show I.d ∈ Iic z from le_of_not_gt h), ENNReal.toReal_ofReal (exp_pos _).le]
    simp only [Pi.one_apply, ENNReal.toReal_one, mul_one]
    rw [Measure.real] at hr
    linarith

theorem weighted_integrable {w g : ℝ → ℝ} (hw : Measurable w) (hn : ∀ v, 0 ≤ w v)
    (hi : Integrable (fun v => w v * g v) I.ranks) : Integrable g (I.weighted w) := by
  rw [weighted, integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simpa only [smul_eq_mul, ENNReal.toReal_ofReal (hn _)] using hi

theorem weighted_integral {w : ℝ → ℝ} (hw : Measurable w) (hn : ∀ v, 0 ≤ w v)
    (g : ℝ → ℝ) : (∫ v, g v ∂I.weighted w) = ∫ v, w v * g v ∂I.ranks := by
  rw [weighted, integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hn _)]

/-- iid/preliminaries.tex:91–100. The contribution from no arrivals is the
constant multiplied by the probability of the empty rectangle. -/
theorem prophet_value :
    I.game.P = exp (-I.rate)*I.d + ∫ v, win v * I.x v ∂I.ranks := by
  have hi : Integrable id ((I.weighted win).map I.x) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable I.measurable.aemeasurable).mpr
      (I.weighted_integrable win_measurable win_nonneg I.win_weight_integrable)
  change 0 + (∫ w, id (I.game.M w) ∂I.game.sample) = _
  rw [zero_add, ← integral_map I.game.measurable_M.aemeasurable measurable_id.aestronglyMeasurable,
    I.prophet_distribution, integral_add_measure _ hi, integral_smul_measure, integral_dirac,
    integral_map I.measurable.aemeasurable measurable_id.aestronglyMeasurable,
    ENNReal.toReal_ofReal (exp_pos _).le, I.weighted_integral win_measurable win_nonneg]
  · rfl
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

end Ranked
end Sharp.IID

