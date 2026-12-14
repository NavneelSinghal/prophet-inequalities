module

public import ProphetSecretary.Proofs.Games.MomentVarianceData
import all ProphetSecretary.Proofs.Games.TrialFee

/-! Interchange of bounded payoffs with the trial integral. The
auxiliary measure may be the mark law or Lebesgue measure on [0,h]. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Sharp.Cloud Topology
namespace Sharp.PS.Moment
open Game

variable {G : Game} {B : ℝ}

theorem part_congr (hb : G.bounded B) (h0 : G.bonus = 0) (j : ℕ)
    {f g : ℝ → ℝ} (he : ∀ v ≥ 0, f v = g v) : part G j f = part G j g := by
  rw [part,part,Trial.as_due,Trial.as_due]
  simp only [Trial.due,he _ (W_nonneg hb h0 j _ (Trial.clamp_mem _))]

theorem part_const_mul (G : Game) (j : ℕ) (a : ℝ) (g : ℝ → ℝ) :
    part G j (fun v => a * g v) = a * part G j g := by
  simp only [part,Trial.pay,← integral_const_mul,mul_ite,mul_zero]

theorem part_pos (G : Game) (j : ℕ) (u : ℝ) :
    part G j (fun v => pos (u-v)) = G.A j u := by
  simp only [part,Trial.pay,A,intervalIntegral.integral_of_le zero_le_one,
    uniform,ind,ite_mul,one_mul,zero_mul]

theorem part_integral_pair (hb : G.bounded B) (h0 : G.bonus = 0) (j : ℕ)
    {μ : Law} [IsFiniteMeasure μ] {g : ℝ → ℝ → ℝ}
    (hg : Measurable (Function.uncurry g)) {K : ℝ} (_hK : 0 ≤ K)
    (hle : ∀ᵐ u ∂μ, ∀ v ≥ 0, |g u v| ≤ K) :
    Integrable (fun u => part G j (g u)) μ ∧
      part G j (fun v => ∫ u, g u v ∂μ) = ∫ u, part G j (g u) ∂μ := by
  have := sample_prob hb
  let f (z : Sample × ℝ) (u : ℝ) := Trial.due G G j (g u) z
  have hm : Measurable (Function.uncurry f) :=
    Measurable.ite ((measurableSet_setOfPred.mpr (measurable_H hb h0 j)).preimage measurable_fst)
      (hg.comp (measurable_snd.prodMk ((measurable_W hb h0 j).comp measurable_fst)))
      measurable_const
  have hi : Integrable (Function.uncurry f) ((G.sample.prod uniform).prod μ) := by
    refine Integrable.of_bound hm.aestronglyMeasurable K ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hle] with z hz
    exact Trial.due_bound hb h0 j hz z.1
  have he (z : Sample × ℝ) :
      Trial.due G G j (fun v => ∫ u, g u v ∂μ) z = ∫ u, f z u ∂μ := by
    unfold f Trial.due
    by_cases hz : G.H j z.2 z.1 <;> simp [hz]
  simp only [part,Trial.as_due,he]
  constructor
  · refine hi.integral_prod_right.congr ?_
    filter_upwards [hi.prod_left_ae] with u hu
    exact integral_prod _ hu
  refine Eq.trans (integral_prod _ hi.integral_prod_left).symm ?_
  refine (integral_integral_swap hi).trans ?_
  apply integral_congr_ae
  filter_upwards [hi.prod_left_ae] with u hu
  exact integral_prod _ hu

theorem part_integral (hb : G.bounded B) (h0 : G.bonus = 0) (j : ℕ)
    {μ : Law} [IsFiniteMeasure μ] {g : ℝ → ℝ → ℝ}
    (hg : Measurable (Function.uncurry g)) {K : ℝ} (hK : 0 ≤ K)
    (hle : ∀ᵐ u ∂μ, ∀ v ≥ 0, |g u v| ≤ K) :
    part G j (fun v => ∫ u, g u v ∂μ) = ∫ u, part G j (g u) ∂μ :=
  (part_integral_pair hb h0 j hg hK hle).2

end Sharp.PS.Moment
