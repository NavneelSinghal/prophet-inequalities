module

public import ProphetSecretary.Proofs.Games.FloorLabel
public import ProphetSecretary.Proofs.Games.FloorMass
public import ProphetSecretary.Proofs.Games.FloorStage
public import ProphetSecretary.Proofs.Games.FloorBand
public import ProphetSecretary.Proofs.Games.FloorLimit

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Floor
open Game
variable {G : Game} {B x b u : ℝ} {F : Game} {j : ℕ} {μ : Law}

/-- The extra contribution of one low source is bounded from below by
its original expected selected amount, scaled by the expiry slope. -/
theorem gain_lower [IsFiniteMeasure μ] (h : G.CompactGame) (hm : Small.Means G)
    (hb : 0 < b) (ha : Accurate G b) (hf : G.lowChange b (allowance G b) F)
    (hj : j ∈ G.indices) (hs : ∀ᵐ x ∂μ, x ∈ Icc 0 b) :
    0.99997 * (∫ x, x * G.R j x ∂μ) ≤ 2 * (∫ x, F.A j x ∂μ) := by
  have hk := h.1.2.1.trans_le (Small.J_le h.1)
  have he := hf.1
  have hjf : 0 < F.J := hf.2.2.1.symm ▸ h.1.2.1
  have hc : Continuous (F.A j) := continuous_iff_continuousAt.mpr fun x =>
    (Cal.A_deriv he.1.choose_spec he.2.1 hjf j x).continuousAt
  have hi : Integrable id μ := Integrable.of_bound measurable_id.aestronglyMeasurable b
    (hs.mono fun x hx => by simpa [abs_of_nonneg hx.1] using hx.2)
  have hi' : Integrable (F.A j) μ := by
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hc.continuousOn : ContinuousOn (F.A j) (Icc 0 b))
    exact Integrable.of_bound hc.measurable.aestronglyMeasurable C (hs.mono hC)
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_mono_ae ((xR_integrable h.1 j (hs.mono fun _ hx => hx.1) hi).const_mul _)
    (hi'.const_mul _)
  filter_upwards [hs] with x hx
  rcases hx.1.eq_or_lt with heq|hp
  · simp [← heq,(Cal.A_zero he.1.choose_spec he.2.1 j).1]
  have hr := (ha G (self_low h hm hb) j hj x ⟨hp,hx.2⟩).2.1
  have hd := (ha F hf j hj x ⟨hp,hx.2⟩).2.2.1
  apply le_of_mul_le_mul_left _ hk
  nlinarith only [hd,mul_le_mul_of_nonneg_left hr hp.le,
    mul_nonneg (Small.alpha_le h.1.1 j).1 (sq_nonneg x)]


theorem band_restore (h : G.CompactGame) (hm : Small.Means G)
    (hb : 0 < b) (ha : Accurate G b) (hu : u ∈ Ioc 0 b) :
    0.99997 * (∫ x in Ioc u b, x * G.R 0 x ∂G.ν) ≤
      2 * ((stage G b ∅ (G.ν.restrict (Ioi u))).V - (blank G b).V) := by
  let σ := G.ν.restrict (Ioc u b)
  have he : G.ν.restrict (Ioi b) + σ = G.ν.restrict (Ioi u) := by
    rw [add_comm,← Measure.restrict_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi,
      Ioc_union_Ioi_eq_Ioi hu.2]
  have hg := h.2.2.2.2.1
  have hh : G.ν (Ioi u) < ⊤ := lt_of_le_of_lt (Measure.le_add_right le_rfl _) (hg.2.2.2.2.2 u hu.1)
  have : IsFiniteMeasure σ := ⟨by
    simp only [σ,Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono Ioc_subset_Ioi_self) hh⟩
  have hd : (blank G b).Enlarged :=
    (stage_low h hm hb ∅ le_rfl Measure.restrict_le_self).1
  have hl (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      G.lowChange b (allowance G b) ((blank G b).addStream (ENNReal.ofReal t • σ)) := by
    apply stage_low h hm hb ∅ (ν:=G.ν.restrict (Ioi b) + ENNReal.ofReal t • σ)
      (Measure.le_add_right le_rfl)
    refine le_trans (b:=G.ν.restrict (Ioi b)+σ) (add_le_add le_rfl ?_)
      (he.le.trans Measure.restrict_le_self)
    intro A
    rw [smul_apply,smul_eq_mul]
    exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr ht.2)
  have hz : (blank G b).addStream σ = stage G b ∅ (G.ν.restrict (Ioi u)) := by
    simp only [blank,addStream,stage,he]
  rw [← hz,mul_comm (2:ℝ),← div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  refine band_gain hd h.1.2.1 (show Integrable id σ from hm.2.integrableOn)
    (fun t ht => (hl t ht).1) ?_
  intro t ht
  rw [div_le_iff₀' (by norm_num : (0:ℝ)<2)]
  exact gain_lower (μ:=σ) h hm hb ha (hl t ht) (Or.inl rfl)
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx => ⟨hu.1.le.trans hx.1.le,hx.2⟩)


def lowPay (G : Game) (b : ℝ) (i : ℕ) := ∫ x in Iic b, x * G.R (i+1) x ∂G.law i

theorem labels_restore (h : G.CompactGame) (hm : Small.Means G)
    (hb : 0 < b) (ha : Accurate G b) (hu : u ∈ Ioc 0 b) (n : ℕ) :
    0.99997 * (∑ i ∈ Finset.range n, G.active.indicator (lowPay G b) i) ≤
      2 * ((stage G b (Iio n) (G.ν.restrict (Ioi u))).V -
        (stage G b ∅ (G.ν.restrict (Ioi u))).V) := by
  let ν := G.ν.restrict (Ioi u)
  have hl (S : Set ℕ) : G.lowChange b (allowance G b) (stage G b S ν) :=
    stage_low h hm hb S (Measure.restrict_mono (Ioi_subset_Ioi hu.2) le_rfl)
      Measure.restrict_le_self
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,show Iio (n+1) = insert n (Iio n) by
      ext i; simp only [mem_insert_iff,mem_Iio]; omega]
    suffices 0.99997 * (G.active.indicator (lowPay G b) n) ≤
        2 * ((stage G b (insert n (Iio n)) ν).V - (stage G b (Iio n) ν).V) by
      unfold ν at this
      linarith only [ih,this]
    by_cases hn : n ∈ G.active
    · rw [indicator_of_mem hn]
      have ho := (h.2.2.2.2.1.2.2.1 n hn).1
      have := ho.1
      have hd := gain_lower (μ:=(G.law n).restrict (Iic b)) (j:=n+1)
        h hm hb ha (hl (Iio n)) (Or.inr ⟨n,hn,rfl⟩)
        ((ae_restrict_of_ae ho.2.1).and (ae_restrict_mem measurableSet_Iic))
      exact hd.trans (mul_le_mul_of_nonneg_left (restore_gain (hl _).1 (hl _).1
        h.1.2.1 hn ho (show n ∉ Iio n from lt_irrefl n)) (by norm_num))
    · have he : (stage G b (insert n (Iio n)) ν).V = (stage G b (Iio n) ν).V := by
        refine Trial.equivalent_V rfl rfl rfl rfl ?_
        intro k hk
        have hne : k ≠ n := fun he => hn (he ▸ (show k ∈ G.active from hk))
        simp only [stage,mem_insert_iff,hne,false_or]
        split_ifs <;> rfl
      rw [indicator_of_notMem hn,he]; simp


open Cut

theorem restore (h : G.CompactGame) (hc : G.calibrated) (hm : Small.Means G)
    (hb : 0 < b) (ha : Accurate G b) :
    0.99997 * (c * m G b) ≤ 2 * (G.V - (blank G b).V) := by
  have hn : 0 ≤ᵐ[G.ν] (id : ℝ → ℝ) := h.2.2.2.2.1.2.2.2.1.mono fun _ hx => hx.1
  have hs : (⋃ n, Ioc (cutoff n) b) = Ioc 0 b := by
    ext x; rw [mem_iUnion]
    exact ⟨fun ⟨i,hi⟩ => ⟨(cutoff_pos i).trans hi.1,hi.2⟩,
      fun hx => (cutoff_tendsto.eventually_lt_const hx.1).exists.imp fun _ he => ⟨he,hx.2⟩⟩
  have hmono : Monotone (fun n => Ioc (cutoff n) b) := by
    intro n k hnk
    exact Ioc_subset_Ioc_left (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr hnk) _))
  have he : G.ν.restrict (Ioc 0 b) = G.ν.restrict (Iic b) := by
    refine Measure.restrict_congr_set ?_
    have hp : ∀ᵐ x ∂G.ν, x ≠ 0 := by
      rw [ae_iff]; simpa using h.1.1.2.2
    filter_upwards [hn,hp] with x hx hx'
    simp [lt_of_le_of_ne (show 0 ≤ x from hx) (Ne.symm hx')]
  have hstream := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Ioc) hmono
    (xR_integrable h.1 0 hn hm.2).integrableOn
  rw [hs,he] at hstream
  have hl := (hasSum_subtype_iff_indicator (s:=G.active) (f:=lowPay G b) |>.mp
    (sum_low h.1 hm b).hasSum).tendsto_sum_nat
  unfold m
  rw [low_mass h.1 hc hm hb]
  apply le_of_tendsto_of_tendsto ((hstream.add hl).const_mul 0.99997)
    (((stage_limit h hm hb).sub_const (blank G b).V).const_mul 2)
  filter_upwards [cutoff_tendsto.eventually_lt_const hb] with n hu
  have hx : cutoff n ∈ Ioc 0 b := ⟨cutoff_pos _,hu.le⟩
  linarith only [labels_restore h hm hb ha hx n,band_restore h hm hb ha hx]

end Sharp.PS.Floor
