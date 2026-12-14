module

public import ProphetSecretary.Proofs.IID.BellmanMeckePath

/-! Conditional on the anchor time and the policy seed, write the
expected gain as an integral over a single inserted Poisson point. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.IID.Ranked
open Game Cloud

namespace Mecke

def extendBatch (b : Batch) (p : Point) : Batch :=
  (b.1+1,Function.update b.2 b.1 p)

theorem measurable_extend : Measurable (Function.uncurry extendBatch) := by
  have hn : Measurable (fun z : Batch × Point => z.1.1 + 1) :=
    (measurable_of_countable Nat.succ).comp measurable_fst.fst
  refine hn.prodMk (Measurable.of_eval fun i => ?_)
  simp only [Function.update_apply]
  exact Measurable.ite (measurableSet_eq_fun measurable_const measurable_fst.fst)
    measurable_snd ((measurable_pi_apply i).comp measurable_fst.snd)

def context (I : Ranked) (q : Bool) (t : ℝ) (P : Set Point) : Set Event :=
  if q then insert (t,1,I.d) (ordinary '' P) else ordinary '' P

theorem extended (I : Ranked) (q : Bool) (t : ℝ) (b : Batch) (p : Point) :
    I.scene q t (extendBatch b p) = insert (ordinary p) (I.scene q t b) := by
  simp only [scene,pointsOf,extendBatch,cloud_update,image_insert_eq]
  split
  · exact insert_comm _ _ _
  · rfl

theorem context_insert (I : Ranked) (q : Bool) (t : ℝ) (b : Batch) (p : Point) :
    context I q t (insert p (cloud b)) = insert (ordinary p) (I.scene q t b) := by
  rw [← extended]
  simp only [scene,pointsOf,extendBatch,cloud_update,context]
  rfl

def credit (C : ℝ → ℝ) (e : Event) (p : Point) :=
  if e = ordinary p then gain C e else 0

def selectedGain (I : Ranked) (q : Bool) (t : ℝ) (r : Policy) (u : ℝ)
    (C : ℝ → ℝ) (b : Batch) (p : Point) :=
  credit C (stop r u (insert (ordinary p) (I.scene q t b))) p

variable {I : Ranked} {s t u : ℝ} {q : Bool} {r : Policy} {C : ℝ → ℝ}

theorem credit_meas (hc : Measurable C) : Measurable (Function.uncurry (credit C)) :=
  Measurable.ite (measurableSet_eq_fun measurable_fst
    (measurable_snd.fst.prodMk (measurable_const.prodMk measurable_snd.snd)))
    ((gain_meas hc).comp measurable_fst) measurable_const

theorem selected_meas (hm : Measurable (fun b => stop r u (I.scene q t b))) (hc : Measurable C) :
    Measurable (Function.uncurry (selectedGain I q t r u C)) := by
  change Measurable (fun z : Batch × Point =>
    credit C (stop r u (insert (ordinary z.2) (I.scene q t z.1))) z.2)
  simp_rw [← extended]
  exact (credit_meas hc).comp ((hm.comp measurable_extend).prodMk measurable_snd)

theorem credit_sum {b : Batch} (hb : Function.Injective b.2)
    (e : Event) (he : e ≠ expiry → e ∈ I.scene q t b) :
    (∑ i ∈ Finset.range b.1, ENNReal.ofReal (credit C e (b.2 i))) = ENNReal.ofReal (gain C e) := by
  by_cases h : source e = 0 ∧ e ≠ expiry
  · obtain he | ⟨i,hi,he⟩ := scene_mem (he h.2)
    · simp [he,source] at h
    · rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi), credit, ite_eq_left he]
      intro j _ hj
      have hn : e ≠ ordinary (b.2 j) := by
        intro h'
        apply hj
        exact hb (congrArg point (h'.symm.trans he))
      simp [credit,hn]
  · have hh : gain C e = 0 := ite_eq_right h
    simp [credit,hh]

theorem integrable_selected (s : ℝ) (hm : Measurable (fun b => stop r u (I.scene q t b)))
    (hc : Measurable C) (hn : ∀ z ∈ Ioc (0:ℝ) 1, 0 ≤ C z) :
    Integrable (Function.uncurry (selectedGain I q t r u C))
      ((batchLaw (I.μ s)).prod (uniform.prod (I.μ s))) := by
  have ht : ∀ᵐ z ∂uniform, z ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  apply (((I.int_μ s).abs.comp_snd uniform).comp_snd (batchLaw (I.μ s))).mono'
    (selected_meas hm hc).aestronglyMeasurable
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=batchLaw (I.μ s))).ae
    ((Measure.quasiMeasurePreserving_fst (ν:=I.μ s)).ae ht)] with z hz
  simp only [Function.uncurry,selectedGain,credit,Real.norm_eq_abs]
  split
  next h =>
    rw [h,abs_of_nonneg (gain_nonneg _ _)]
    unfold gain
    split
    · exact max_le ((sub_le_self _ (hn _ hz)).trans (le_abs_self _)) (abs_nonneg _)
    · exact abs_nonneg _
  next => rw [abs_zero]; exact abs_nonneg _

theorem inserted_gain (s : ℝ) (hm : Measurable (fun b => stop r u (I.scene q t b)))
    (hc : Measurable C) (hn : ∀ z ∈ Ioc (0:ℝ) 1, 0 ≤ C z) :
    (∫ b, gain C (stop r u (I.scene q t b)) ∂batchLaw (I.μ s)) =
      ∫ b, ∫ p, selectedGain I q t r u C b p ∂uniform.prod (I.μ s) ∂batchLaw (I.μ s) := by
  let F (P : Set Point) (p : Point) :=
    ENNReal.ofReal (credit C (stop r u (context I q t P)) p)
  have hf : Measurable (fun z : Batch × Point => F (cloud z.1) z.2) :=
    ((credit_meas hc).comp ((hm.comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal
  have hs := selected_meas hm hc
  have he (b : Batch) (p : Point) :
      F (insert p (cloud b)) p = ENNReal.ofReal (selectedGain I q t r u C b p) := by
    unfold F selectedGain
    rw [context_insert]
  have hi : Measurable (fun z : Batch × Point => F (insert z.2 (cloud z.1)) z.2) := by
    simp_rw [he]
    exact hs.ennreal_ofReal
  have h := Cloud.mecke (I.μ s) F hf hi
  simp_rw [he] at h
  have hint := integrable_selected s hm hc hn
  have hnn : 0 ≤ᵐ[(batchLaw (I.μ s)).prod (uniform.prod (I.μ s))]
      Function.uncurry (selectedGain I q t r u C) := by
    apply ae_of_all
    rintro ⟨b,p⟩
    change 0 ≤ credit C _ _
    unfold credit
    split
    · exact gain_nonneg _ _
    · exact le_rfl
  change _ = ∫ b, ∫ p, Function.uncurry (selectedGain I q t r u C) (b,p)
    ∂uniform.prod (I.μ s) ∂batchLaw (I.μ s)
  rw [← integral_prod _ hint, integral_eq_lintegral_of_nonneg_ae hnn hs.aestronglyMeasurable,
    lintegral_prod_symm _ hs.ennreal_ofReal.aemeasurable]
  simp only [Function.uncurry_apply_pair]
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => gain_nonneg _ _)
      ((gain_meas hc).comp hm).aestronglyMeasurable, ← h]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [Cloud.batch_injective (I.μ s)] with b hb
  exact (credit_sum hb _ stop_mem).symm

end Mecke
end Sharp.IID.Ranked
