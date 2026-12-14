module

public import ProphetSecretary.Proofs.Games.RaiseMax
public import ProphetSecretary.Proofs.Games.RaiseLaws

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Raise
open Game
variable {G : Game} {B x b u : ℝ} {F : Game} {i j : ℕ} {y : ℝ} {μ : Law}

theorem compare_max {μ ν : Law} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : ℝ → ℝ} (hc : Continuous A) (hn : ∀ x, 0 ≤ A x)
    (hm : ∀ᵐ x ∂μ, x ∈ Icc 0 B) (hv : ∀ᵐ x ∂ν, x ∈ Icc 0 B) (hy : ∀ᵐ x ∂ν, x < y) :
    (∫ x, A x ∂(μ.prod ν).map (fun p => max p.1 p.2)) ≤
      (∫ x, A x ∂μ) + μ.real (Iio y) * ∫ z, A z ∂ν := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn : ContinuousOn A (Icc 0 B))
  have hi := Integrable.of_bound hc.measurable.aestronglyMeasurable C (hm.mono hC)
  have hj := Integrable.of_bound hc.measurable.aestronglyMeasurable C (hv.mono hC)
  have hk : Integrable (fun p => A (max p.1 p.2)) (μ.prod ν) := by
    refine Integrable.of_bound (hc.measurable.comp
      (measurable_fst.max measurable_snd)).aestronglyMeasurable C ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hm,Measure.quasiMeasurePreserving_snd.ae hv]
      with p hp hq
    exact hC _ ⟨hp.1.trans (le_max_left _ _),max_le hp.2 hq.2⟩
  rw [integral_map (measurable_fst.max measurable_snd).aemeasurable
    hc.measurable.aestronglyMeasurable,integral_prod _ hk,← smul_eq_mul,← setIntegral_const,
    ← integral_indicator measurableSet_Iio,← integral_add hi ((integrable_const _).indicator _)]
  · apply integral_mono_ae hk.integral_prod_left
      (hi.add ((integrable_const _).indicator measurableSet_Iio))
    filter_upwards with x
    rw [Pi.add_apply]
    by_cases hx : x < y
    · rw [indicator_of_mem (show x ∈ Iio y from hx)]
      have hint : Integrable (fun z => A (max x z)) ν := by
        refine Integrable.of_bound (hc.measurable.comp
          (measurable_const.max measurable_id)).aestronglyMeasurable (max ‖A x‖ C) ?_
        filter_upwards [hv] with z hz
        rcases le_total x z with he|he
        · rw [max_eq_right he]; exact (hC z hz).trans (le_max_right _ _)
        · rw [max_eq_left he]; exact le_max_left _ _
      have ht := integral_mono hint ((integrable_const (A x)).add hj) (fun z => by
        simp only [Pi.add_apply]
        rcases le_total x z with h|h
        · rw [max_eq_right h]; exact le_add_of_nonneg_left (hn _)
        · rw [max_eq_left h]; exact le_add_of_nonneg_right (hn _))
      simpa only [Pi.add_apply,integral_add (integrable_const _) hj,integral_const,probReal_univ,one_smul] using ht
    · rw [indicator_of_notMem (show x ∉ Iio y from hx),add_zero]
      exact (integral_congr_ae (g:=fun _ => A x)
        (hy.mono fun z hz => by rw [max_eq_left (hz.le.trans (le_of_not_gt hx))])).trans_le
          (by simp)
  · exact measurableSet_Iio


theorem direct (h : Setup G i y) (hf : (G.raised i y).bounded G.V) :
    (G.raised i y).V - G.V ≤
    (G.law i).real (Iio y) * (∫ x, (G.raised i y).A (i+1) x ∂Z G i y) := by
  let F := G.raised i y
  have he : F.Enlarged := ⟨⟨_,hf⟩,h.unit.1.2⟩
  have hj : 0 < F.J := show 0 < G.J by rw [h.unit.2.1]; exact zero_lt_one
  have ho := h.bound.2.2.1 i h.active
  have ho' := hf.2.2.1 i h.active
  have := ho.1.1
  have := ho'.1.1
  have := Z_prob h
  have hs : Trial.Shift F G (i+1) (G.law i) (F.law i) 1 := by
    refine ⟨rfl,rfl,?_,fun _ => rfl,?_⟩
    · intro k hk
      exact (Function.update_of_ne (show k ≠ i by omega) _ _).symm
    · simp [Game.marks,add_comm]
  have hl := Floor.label_gain he h.unit.1 hj ho.1.2.2 ho'.1.2.2 h.active hs
  have hc : Continuous (F.A (i+1)) := continuous_iff_continuousAt.mpr fun x =>
    (Cal.A_deriv hf he.2.1 hj _ x).continuousAt
  have hn (x : ℝ) : 0 ≤ F.A (i+1) x := by
    refine integral_nonneg fun w => intervalIntegral.integral_nonneg zero_le_one fun t _ => ?_
    exact mul_nonneg (by unfold ind; split <;> norm_num) (le_max_right _ _)
  have hz := Z_ranges h
  have hg := compare_max hc hn (ho.1.2.1.and ho.2)
    (hz.mono fun _ hx => ⟨hx.1,hx.2.le.trans h.level.2⟩) (hz.mono fun _ hx => hx.2)
  have hf' : F.law i = ((G.law i).prod (Z G i y)).map (fun p => max p.1 p.2) := by
    simp [F,raised,change,Z]
  rw [← hf'] at hg
  change F.V - G.V ≤ (G.law i).real (Iio y) * (∫ x, F.A (i+1) x ∂Z G i y)
  linarith only [hg,hl]

end Sharp.PS.Raise
