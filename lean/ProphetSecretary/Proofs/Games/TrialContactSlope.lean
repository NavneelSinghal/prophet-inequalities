module

public import ProphetSecretary.Proofs.Games.TrialContactLaw
public import ProphetSecretary.Proofs.Games.FloorR
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! Uniform continuity estimates for a trial across all ordinary sources. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Contact
open Game

variable {E : Normal} {x y : ℝ} {j : ℕ}

private def takes (E : Normal) (j : ℕ) (x : ℝ) :=
  {z : Sample × ℝ | E.G.H j z.2 z.1 ∧ E.G.W j (max 0 (min 1 z.2)) z.1 < x}

private theorem meas (h : E.valid) (j : ℕ) (x : ℝ) : MeasurableSet (takes E j x) :=
  (measurableSet_setOfPred.mpr (measurable_H h.2.2.2.1 h.1.1.2.1 j)).inter
    (measurableSet_lt (measurable_W h.2.2.2.1 h.1.1.2.1 j) measurable_const)

private theorem prob_R (h : E.valid) (j : ℕ) (x : ℝ) :
    E.G.R j x = (E.G.sample.prod uniform).real (takes E j x) := by
  have := sample_prob h.2.2.2.1
  rw [← ENNReal.toReal_ofReal (Floor.R_nonneg _ _ _),Cal.R_lintegral h.2.2.2.1 h.1.1.2.1,
    measureReal_def,Measure.prod_apply_symm (meas h j x)]
  congr 1
  apply lintegral_congr_ae
  have hu : ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  filter_upwards [hu] with t ht
  rw [← setLIntegral_one,← lintegral_indicator (measurable_prodMk_right (meas h j x))]
  apply lintegral_congr
  intro w
  simp only [indicator,mem_preimage,takes,mem_ofPred_eq,W_clamp _ _ _ (Ioc_subset_Icc_self ht)]

theorem R_bound (h : E.valid) : ∃ κ > (0:ℝ), ∀ (j : ℕ) (x y : ℝ), x ≤ y →
    E.G.R j y - E.G.R j x ∈ Icc 0 ((y-x)/κ) := by
  have hb := h.2.2.2.1
  have := sample_prob hb
  obtain ⟨κ,hκ,hu⟩ := Time.finite hb h.1.2.1 h.1.1.2.1 h.2.2.1
  refine ⟨κ,hκ,fun j x y hxy => ?_⟩
  let S := takes E j y \ takes E j x
  have hs : MeasurableSet S := (meas h j y).diff (meas h j x)
  have he : takes E j x ⊆ takes E j y := fun _ hz => ⟨hz.1,hz.2.trans_le hxy⟩
  rw [prob_R h j x,prob_R h j y,← measureReal_sdiff he (meas h j x)]
  refine ⟨measureReal_nonneg,?_⟩
  rw [measureReal_def,Measure.prod_apply hs]
  apply (ENNReal.toReal_le_of_le_ofReal (div_nonneg (sub_nonneg.mpr hxy) hκ.le))
  refine le_trans (b := ∫⁻ _ : Sample, ENNReal.ofReal ((y-x)/κ) ∂E.G.sample) ?_ (by simp)
  apply lintegral_mono
  intro w
  dsimp only
  rw [uniform,← restrict_Ioo_eq_restrict_Ioc,Measure.restrict_apply
    (measurable_prodMk_left hs)]
  let T := Prod.mk w ⁻¹' S ∩ Ioo (0:ℝ) 1
  have hh (t : ℝ) (ht : t ∈ T) : E.G.W j t w ∈ Ico x y := by
    have hh := ht.1
    simp only [S,Set.mem_sdiff,mem_preimage,takes,mem_ofPred_eq,
      W_clamp _ _ _ (Ioo_subset_Icc_self ht.2)] at hh
    exact ⟨le_of_not_gt fun he => hh.2 ⟨hh.1.1,he⟩,hh.1.2⟩
  have hdist (t : ℝ) (ht : t ∈ T) (u : ℝ) (hu' : u ∈ T) : u-t ≤ (y-x)/κ := by
    rcases le_or_gt u t with hle|hlt
    · exact (sub_nonpos.mpr hle).trans (div_nonneg (sub_nonneg.mpr hxy) hκ.le)
    have hs : (E.G.without j).pending w u ⊆ (E.G.without j).pending w t :=
      fun _ hi => ⟨hi.1,hlt.trans hi.2⟩
    have ha : (E.G.without j).pending w t ⊆ E.G.active := fun _ hi => hi.1.1
    have h₁ : 1-u ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr hu'.2.2,sub_le_self _ hu'.2.1.le⟩
    have h₂ : 1-t ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr ht.2.2,sub_le_self _ ht.2.1.le⟩
    have hh' := hu _ ha _ h₁ h₁.1.le (1-t) ⟨sub_lt_sub_left hlt _,h₂.2⟩
    rw [sub_sub_sub_cancel_left] at hh'
    rw [le_div_iff₀' hκ]
    exact hh'.trans (sub_le_sub (hh t ht).2.le ((hh u hu').1.trans
      (v_mono hb (Ioc_subset_Icc_self h₁) hs)))
  refine (Real.volume_le_diam T).trans (Metric.ediam_le ?_)
  intro t ht u hu'
  rw [edist_dist,Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr ⟨hdist u hu' t ht,hdist t ht u hu'⟩)

theorem A_bound (h : E.valid) (j : ℕ) (hxy : x ≤ y) :
    E.G.A j y - E.G.A j x ∈ Icc 0 (y-x) := by
  rcases hxy.eq_or_lt with rfl|hlt
  · simp
  have ha := Cal.A_deriv h.2.2.2.1 h.1.1.2.1 h.1.2.1 j
  have hc : Continuous (E.G.A j) := continuous_iff_continuousAt.mpr fun x => (ha x).continuousAt
  obtain ⟨z,_,he⟩ := exists_hasDerivAt_eq_slope (E.G.A j) (E.G.R j) hlt hc.continuousOn
    (fun z _ => ha z)
  rw [eq_div_iff (sub_pos.mpr hlt).ne'] at he
  rw [← he]
  exact ⟨mul_nonneg (Floor.R_nonneg _ _ _) (sub_nonneg.mpr hlt.le),
    mul_le_of_le_one_left (sub_nonneg.mpr hlt.le) (Floor.R_le_one h.1 j z)⟩

end Sharp.PS.Contact
