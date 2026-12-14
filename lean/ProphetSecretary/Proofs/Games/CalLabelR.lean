module

public import ProphetSecretary.Proofs.Games.CalLabelInsert

/-! The acceptance probability of a fresh mark, with the clock integrated last. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Cal
open Game

theorem R_lintegral {G : Game} {B : ℝ} (h : G.bounded B) (hb : G.bonus = 0)
    (j : ℕ) (x : ℝ) :
    ENNReal.ofReal (G.R j x) =
      ∫⁻ t, ∫⁻ w, if G.H j t w ∧ G.W j t w < x then 1 else 0 ∂G.sample ∂uniform := by
  have := sample_prob h
  let f (z : Sample × ℝ) := ind (G.H j z.2 z.1 ∧ G.W j (max 0 (min 1 z.2)) z.1 < x)
  have hm : Measurable f :=
    Measurable.ite ((measurableSet_setOfPred.mpr (measurable_H h hb j)).inter
      (measurableSet_lt (measurable_W h hb j) measurable_const)) measurable_const measurable_const
  have hi : Integrable f (G.sample.prod uniform) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun z => ?_)
    unfold f ind
    split <;> simp
  have hp : ∀ᵐ z ∂G.sample.prod uniform, 0 ≤ f z := by
    filter_upwards with z
    unfold f ind
    split <;> simp
  have he : G.R j x = ∫ z, f z ∂G.sample.prod uniform := by
    rw [integral_prod _ hi,Game.R]
    apply integral_congr_ae
    filter_upwards with w
    rw [intervalIntegral.integral_of_le zero_le_one]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [f,G.W_clamp j w (Ioc_subset_Icc_self ht)]
  rw [he,ofReal_integral_eq_lintegral_ofReal hi hp,
    lintegral_prod_symm _ hm.ennreal_ofReal.aemeasurable]
  have hu : ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  apply lintegral_congr_ae
  filter_upwards [hu] with t ht
  apply lintegral_congr_ae
  filter_upwards with w
  simp only [f,G.W_clamp j w (Ioc_subset_Icc_self ht),ind]
  split <;> simp

end Sharp.PS.Cal
