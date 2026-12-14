module

public import ProphetSecretary.Proofs.IID.BellmanData

/-! Control all selected stream gains by the total absolute mark
of the Poisson sample. This allows unbounded integrable mark laws. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.IID.Ranked
open Game Cloud

theorem sum_integrable (I : Ranked) (s : ℝ) :
    Integrable (fun b : Batch => ∑ i ∈ Finset.range b.1, |(b.2 i).2|) (batchLaw (I.μ s)) := by
  let f (_ : Set Point) (p : Point) := ENNReal.ofReal |p.2|
  have hm : Measurable (fun z : Batch × Point => ENNReal.ofReal |z.2.2|) :=
    (continuous_abs.measurable.comp measurable_snd.snd).ennreal_ofReal
  have he := Cloud.mecke (I.μ s) f hm hm
  have hi : Integrable (fun p : Point => |p.2|) (uniform.prod (I.μ s)) :=
    (I.int_μ s).abs.comp_snd _
  refine ⟨Measurable.aestronglyMeasurable ?_, ?_⟩
  · apply measurable_from_prod_countable_right
    intro n
    exact Finset.measurable_fun_sum (Finset.range n) (f:=fun i (w : Tape) => |(w i).2|)
      fun i _ => continuous_abs.measurable.comp (measurable_pi_apply i).snd
  · apply (hasFiniteIntegral_iff_ofReal
      (.of_forall fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
    simp only [f, lintegral_const, measure_univ, mul_one] at he
    rw [he, ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun p => abs_nonneg _)]
    exact ENNReal.ofReal_lt_top

theorem batch_time_ae (ν : Law) [IsFiniteMeasure ν] {P : ℝ → Prop}
    (h : ∀ᵐ z ∂uniform, P z) :
    ∀ᵐ b ∂batchLaw ν, ∀ i, P (b.2 i).1 := by
  apply ae_all_iff.mpr
  intro i
  have ht : MeasurePreserving (fun b : Batch => (b.2 i).1) (batchLaw ν) uniform :=
    measurePreserving_fst.comp ((measurePreserving_eval_infinitePi
      (fun _ : ℕ => uniform.prod (normalize ν)) i).comp measurePreserving_snd)
  exact ht.quasiMeasurePreserving.ae h

variable {I : Ranked} {s t u : ℝ} {q : Bool} {r : Policy} {C : ℝ → ℝ}

theorem stop_mem {E : Set Event} (h : stop r u E ≠ expiry) :
    stop r u E ∈ E := by
  unfold stop first at h ⊢
  split_ifs at h ⊢ with he
  · exact he.exists.choose_spec.1.1
  · contradiction

theorem scene_mem {e : Event} {b : Batch} (h : e ∈ I.scene q t b) :
    e = (t,1,I.d) ∨ ∃ i < b.1, e = ordinary (b.2 i) := by
  have hh (he : e ∈ pointsOf b) : ∃ i < b.1, e = ordinary (b.2 i) := by
    obtain ⟨_,⟨i,hi,rfl⟩,rfl⟩ := he
    exact ⟨i,hi,rfl⟩
  unfold scene at h
  split_ifs at h
  · exact h.imp_right hh
  · exact Or.inr (hh h)

theorem gain_meas (hc : Measurable C) : Measurable (gain C) := by
  unfold gain source pos amount
  exact Measurable.ite
    ((measurableSet_eq_fun measurable_snd.fst measurable_const).inter
      (measurableSet_eq_fun measurable_id measurable_const).compl)
    ((measurable_snd.snd.sub (hc.comp measurable_fst)).max measurable_const) measurable_const

theorem gain_nonneg (C : ℝ → ℝ) (e : Event) : 0 ≤ gain C e := by
  unfold gain pos
  split
  · exact le_max_right _ _
  · exact le_rfl

theorem gain_integrable (_ht : t ∈ Ioo (0:ℝ) 1)
    (hm : Measurable (fun b => stop r u (I.scene q t b)))
    (hc : Measurable C) (hn : ∀ z ∈ Ioc (0:ℝ) 1, 0 ≤ C z) :
    Integrable (fun b => gain C (stop r u (I.scene q t b))) (batchLaw (I.μ s)) := by
  apply (I.sum_integrable s).mono' ((gain_meas hc).comp hm).aestronglyMeasurable
  filter_upwards [batch_time_ae (I.μ s) (show ∀ᵐ z ∂uniform, z ∈ Ioc (0:ℝ) 1 from
    ae_restrict_mem measurableSet_Ioc)] with b hb
  rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (gain_nonneg _ _)]
  unfold gain
  split
  next h =>
    rcases scene_mem (stop_mem h.2) with he | ⟨i,hi,he⟩
    · simp [he,source] at h
    · rw [he]
      refine le_trans ?_ (Finset.single_le_sum (f:=fun j => |(b.2 j).2|)
        (fun j _ => abs_nonneg _) (Finset.mem_range.mpr hi))
      exact max_le ((sub_le_self _ (hn _ (hb i))).trans (le_abs_self _)) (abs_nonneg _)
  next => exact Finset.sum_nonneg fun _ _ => abs_nonneg _

end Sharp.IID.Ranked
