module

public import ProphetSecretary.Proofs.Games.Refresh
public import ProphetSecretary.Proofs.Games.Truncate

/-! A single-label change of law in ps/at.tex, Lemma at:variation.
The same sample of all other offers can be used after the change. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Sharp.Cloud

namespace Sharp.PS.Prophet
open Game

variable {G : Game} {i : ℕ} {B ε : ℝ} {μ ν : Law}

theorem mix_offer (ho : Offer μ) (ho' : Offer ν) (hε : ε ∈ Icc 0 1) :
    Offer (mix μ ν ε) := by
  have := ho.1
  have := ho'.1
  refine ⟨⟨?_⟩,ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure ho.2.1 _,
    Measure.ae_smul_measure ho'.2.1 _⟩,(ho.2.2.smul_measure ENNReal.ofReal_ne_top).add_measure
      (ho'.2.2.smul_measure ENNReal.ofReal_ne_top)⟩
  simp only [mix,add_apply,smul_apply,smul_eq_mul,measure_univ,mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hε.2) hε.1,sub_add_cancel,ENNReal.ofReal_one]

theorem bounded_change (h : G.bounded B) (i : ℕ) (ho : Offer μ) (hu : ∀ᵐ x ∂μ, x ≤ B) :
    (G.change i μ).bounded B := by
  have := ho.1
  refine ⟨h.1,h.2.1,?_,h.2.2.2.1,h.2.2.2.2.1,?_⟩
  · intro j hj
    by_cases hji : j = i
    · subst j
      simpa only [change,Function.update_self] using And.intro ho hu
    · simpa only [change,Function.update_of_ne hji] using h.2.2.1 j hj
  · intro x hx
    have hc := h.2.2.2.2.2 x hx
    rw [intensity,add_apply,Measure.sum_apply _ measurableSet_Ioi] at hc ⊢
    rw [tsum_eq_add_tsum_ite i]
    refine ENNReal.add_lt_top.mpr ⟨(ENNReal.add_lt_top.mp hc).1,ENNReal.add_lt_top.mpr ⟨?_,?_⟩⟩
    · simp only [change,Function.update_self]
      split_ifs
      · exact measure_lt_top _ _
      · simp
    · refine lt_of_le_of_lt (tsum_le_tsum ?_) (ENNReal.add_lt_top.mp hc).2
      intro j
      by_cases hj : j = i
      · simp [hj]
      · simp [change,hj]

theorem bounded_mix (h : G.bounded B) (hi : i ∈ G.active) (ho : Offer μ)
    (hu : ∀ᵐ x ∂μ, x ≤ B) (hε : ε ∈ Icc 0 1) :
    (G.change i (mix (G.law i) μ ε)).bounded B := by
  obtain ⟨hl,ha⟩ := h.2.2.1 i hi
  exact bounded_change h i (mix_offer hl ho hε) (ae_add_measure_iff.mpr
    ⟨Measure.ae_smul_measure ha _,Measure.ae_smul_measure hu _⟩)

theorem enlarged_mix (h : G.Enlarged) (hi : i ∈ G.active) (ho : Offer μ)
    (hu : ∃ B, ∀ᵐ x ∂μ, x ≤ B) (hε : ε ∈ Icc 0 1) :
    (G.change i (mix (G.law i) μ ε)).Enlarged := by
  obtain ⟨B,hB⟩ := h.1
  obtain ⟨D,hD⟩ := hu
  exact ⟨⟨max B D,bounded_mix (Prize.widen hB (le_max_left _ _)) hi ho
    (hD.mono fun _ hx => hx.trans (le_max_right _ _)) hε⟩,h.2⟩

private def erase (i : ℕ) (w : Sample) : Sample :=
  (fun j => if j = i then ((0:ℝ), (0:ℝ)) else w.1 j,w.2)

private theorem erase_map (h : G.bounded B) (i : ℕ) :
    MeasurePreserving (erase i) G.sample
      ((Measure.infinitePi fun j => if j = i then Measure.dirac (0,0) else G.clocks j).prod
        (Measure.infinitePi G.batches)) := by
  have := clocks_prob h
  have := batches_prob h
  have hf (j : ℕ) : MeasurePreserving (fun x => if j = i then (0,0) else x) (G.clocks j)
      (if j = i then Measure.dirac (0,0) else G.clocks j) := by
    by_cases hj : j = i
    · simp only [hj,ite_true]
      exact ⟨measurable_const, by rw [Measure.map_const,measure_univ,one_smul]⟩
    · simp only [hj,ite_false]
      exact MeasurePreserving.id _
  exact (Cut.mapFamily hf).prod (MeasurePreserving.id (Measure.infinitePi G.batches))

theorem refresh_change (h : G.bounded B) (hi : i ∈ G.active)
    (h' : (G.change i μ).bounded B) :
    MeasurePreserving (fun z => refresh i z.1 z.2)
      ((uniform.prod μ).prod G.sample) (G.change i μ).sample := by
  let H := G.change i μ
  have := sample_prob h
  have := sample_prob h'
  have hc : H.clocks i = uniform.prod μ := by simp [H,clocks,change,hi]
  have hm := refresh_map h' i
  rw [hc] at hm
  let F (z : (ℝ × ℝ) × Sample) := refresh i z.1 z.2
  have hid : F ∘ Prod.map id (erase i) = F := by
    funext z
    refine Prod.ext (funext fun j => ?_) rfl
    by_cases hj : j = i <;> simp [F,refresh,erase,hj]
  have he : G.sample.map (erase i) = H.sample.map (erase i) := by
    rw [(erase_map h i).map_eq,(erase_map h' i).map_eq]
    have heq : (fun j => if j = i then Measure.dirac (0,0) else G.clocks j) =
        (fun j => if j = i then Measure.dirac (0,0) else H.clocks j) := by
      funext j
      by_cases hj : j = i <;> simp [H,clocks,change,hj]
    rw [heq]
    rfl
  refine ⟨hm.measurable,?_⟩
  have hp (ρ : Measure Sample) [IsProbabilityMeasure ρ] :
      ((uniform.prod μ).prod (ρ.map (erase i))).map F = ((uniform.prod μ).prod ρ).map F := by
    have hem := (erase_map h i).measurable
    rw [← Measure.map_id (μ:=uniform.prod μ),Measure.map_prod_map _ _ measurable_id hem,
      Measure.map_map hm.measurable (measurable_id.prodMap hem),hid,Measure.map_id]
  exact (hp G.sample).symm.trans (by rw [he,hp]; exact hm.map_eq)

end Sharp.PS.Prophet
