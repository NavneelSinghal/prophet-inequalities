module

public import ProphetSecretary.Proofs.Prices.AreaLipReach
public import ProphetSecretary.Proofs.Games.FloorR

/-! The distinguished label's acceptance probability. At a fixed sample
the price drops at speed at least T₀(rate), even when offers arrive. Thus
the times when the price lies between x and y have bounded diameter. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Area
open Game PS

variable {E : Normal} {x y : ℝ}

private def takes (E : Normal) (x : ℝ) :=
  {z : Sample × ℝ | E.G.H 1 z.2 z.1 ∧ E.G.W 1 (max 0 (min 1 z.2)) z.1 < x}

private theorem meas (h : E.valid) (x : ℝ) : MeasurableSet (takes E x) :=
  (measurableSet_setOfPred.mpr (measurable_H h.2.2.2.1 h.1.1.2.1 1)).inter
    (measurableSet_lt (measurable_W h.2.2.2.1 h.1.1.2.1 1) measurable_const)

private theorem prob_R (h : E.valid) (x : ℝ) :
    E.G.R 1 x = (E.G.sample.prod uniform).real (takes E x) := by
  have := sample_prob h.2.2.2.1
  rw [← ENNReal.toReal_ofReal (Floor.R_nonneg _ _ _),Cal.R_lintegral h.2.2.2.1 h.1.1.2.1,
    measureReal_def,Measure.prod_apply_symm (meas h x)]
  congr 1
  apply lintegral_congr_ae
  have hu : ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  filter_upwards [hu] with t ht
  rw [← setLIntegral_one,← lintegral_indicator (measurable_prodMk_right (meas h x))]
  apply lintegral_congr
  intro w
  simp only [indicator,mem_preimage,takes,mem_ofPred_eq,W_clamp _ _ _ (Ioc_subset_Icc_self ht)]

private theorem prob_le (h : E.valid) {S : Set (Sample × ℝ)} (hs : MeasurableSet S)
    {d : ℝ} (hd : 0 ≤ d)
    (ht : ∀ w, volume (Prod.mk w ⁻¹' S ∩ Ioo (0:ℝ) 1) ≤ ENNReal.ofReal d) :
    (E.G.sample.prod uniform).real S ≤ d := by
  have := sample_prob h.2.2.2.1
  rw [measureReal_def,Measure.prod_apply hs]
  apply ENNReal.toReal_le_of_le_ofReal hd
  refine le_trans (b := ∫⁻ _ : Sample, ENNReal.ofReal d ∂E.G.sample) ?_ (by simp)
  apply lintegral_mono
  intro w
  dsimp only
  rw [uniform,← restrict_Ioo_eq_restrict_Ioc,Measure.restrict_apply
    (measurable_prodMk_left hs)]
  exact ht w

theorem R_le (h : E.valid) (hx : 0 ≤ x) : E.G.R 1 x ≤ x := by
  rw [prob_R h]
  refine prob_le h (meas h x) hx fun w => ?_
  refine le_trans (measure_mono (t := Ioo (1-x) 1) ?_) ?_
  · rintro t ⟨ht,hu⟩
    have hs : 1-t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hu.2.le,sub_le_self _ hu.1.le⟩
    have hw := wait_le_V (bounded_subset h.2.2.2.1 ((E.G.without 1).pending w t) hs)
    change (1-t)*E.G.J + E.G.bonus ≤ E.G.W 1 t w at hw
    rw [h.2.1,h.1.1.2.1,mul_one,add_zero] at hw
    simp only [mem_preimage,takes,mem_ofPred_eq,W_clamp _ _ _ (Ioo_subset_Icc_self hu)] at ht
    exact ⟨sub_lt_comm.mp (hw.trans_lt ht.2),hu.2⟩
  · rw [Real.volume_Ioo,sub_sub_cancel]

theorem lip_R (h : E.valid) (_hx : 0 ≤ x) (hxy : x ≤ y) :
    T₀ E.rate * (E.G.R 1 y - E.G.R 1 x) ≤ y - x := by
  have := sample_prob h.2.2.2.1
  have hk := Movement.T₀_pos E.rate
  let S := takes E y \ takes E x
  have hs : MeasurableSet S := (meas h y).diff (meas h x)
  have he : takes E x ⊆ takes E y := fun _ hz => ⟨hz.1,hz.2.trans_le hxy⟩
  rw [← le_div_iff₀' hk,prob_R h x,prob_R h y,← measureReal_sdiff he (meas h x)]
  have hd := div_nonneg (sub_nonneg.mpr hxy) hk.le
  refine prob_le h hs hd fun w => ?_
  let T := Prod.mk w ⁻¹' S ∩ Ioo (0:ℝ) 1
  have hh (t : ℝ) (ht : t ∈ T) : E.G.W 1 t w ∈ Ico x y := by
    have hh := ht.1
    simp only [S,Set.mem_sdiff,mem_preimage,takes,mem_ofPred_eq,
      W_clamp _ _ _ (Ioo_subset_Icc_self ht.2)] at hh
    exact ⟨le_of_not_gt fun he => hh.2 ⟨hh.1.1,he⟩,hh.1.2⟩
  have hdist (t : ℝ) (ht : t ∈ T) (u : ℝ) (hu : u ∈ T) :
      u-t ≤ (y-x)/T₀ E.rate := by
    rcases le_or_gt u t with hle|hlt
    · exact (sub_nonpos.mpr hle).trans hd
    have hs : E.ordinary.pending w u ⊆ E.ordinary.pending w t :=
      fun _ hi => ⟨hi.1,hlt.trans hi.2⟩
    have ha : E.ordinary.pending w t ⊆ E.ordinary.active := fun _ hi => hi.1
    have h₁ : 1-u ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr hu.2.2,sub_le_self _ hu.2.1.le⟩
    have hh' := slope h ha h₁ (t := 1-t) ⟨sub_lt_sub_left hlt _,sub_le_self _ ht.2.1.le⟩
    rw [sub_sub_sub_cancel_left] at hh'
    rw [le_div_iff₀' hk]
    exact hh'.trans (sub_le_sub (hh t ht).2.le ((hh u hu).1.trans
      (v_mono h.2.2.2.1 (Ioc_subset_Icc_self h₁) hs)))
  refine (Real.volume_le_diam T).trans (Metric.ediam_le ?_)
  intro t ht u hu
  rw [edist_dist,Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr ⟨hdist u hu t ht,hdist t ht u hu⟩)

end Sharp.Prices.Area
