module

public import ProphetSecretary.Proofs.Games.TrialField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Trial
open Flow


/- The reward attached to a trial time in at.tex:712–744. Extend the
price to all real times by clamping, for joint measurability. -/

variable {G R F : Game} {B BR BF K L : ℝ} {g k : ℝ → ℝ}

private def due (R F : Game) (j : ℕ) (g : ℝ → ℝ) (z : Sample × ℝ) :=
  if R.H j z.2 z.1 then g (F.W j (max 0 (min 1 z.2)) z.1) else 0

private theorem clamp_mem (t : ℝ) : max 0 (min 1 t) ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

private theorem as_due (G R F : Game) (j : ℕ) (g : ℝ → ℝ) :
    pay G R F j g = ∫ w, ∫ t, due R F j g (w,t) ∂uniform ∂G.sample := by
  apply integral_congr_ae
  filter_upwards with w
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioc]
    with t ht
  simp only [due,F.W_clamp j w (Ioc_subset_Icc_self ht)]

private theorem due_bound (hf : F.bounded BF) (hfb : F.bonus = 0)
    (j : ℕ) (hK : ∀ x ≥ 0, |g x| ≤ K) (z : Sample × ℝ) :
    ‖due R F j g z‖ ≤ K := by
  rw [due,Real.norm_eq_abs]
  split
  · exact hK _ (Game.W_nonneg hf hfb j z.1 (clamp_mem z.2))
  · rw [abs_zero]
    exact (abs_nonneg _).trans (hK 0 le_rfl)

theorem abs_pay_le (h : G.bounded B) (hf : F.bounded BF) (hfb : F.bonus = 0)
    (j : ℕ) (hK : ∀ x ≥ 0, |g x| ≤ K) : |pay G R F j g| ≤ K := by
  have := Game.sample_prob h
  rw [as_due,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=K) ?_).trans_eq (by simp)
  filter_upwards with w
  exact (norm_integral_le_of_norm_le_const (.of_forall fun t =>
    due_bound (R:=R) hf hfb j hK (w,t))).trans_eq (by simp)

private theorem due_int (h : G.bounded B) (hr : R.bounded BR) (hrb : R.bonus = 0)
    (hf : F.bounded BF) (hfb : F.bonus = 0) (j : ℕ) (hg : Continuous g)
    (hK : ∀ x ≥ 0, |g x| ≤ K) : Integrable (due R F j g) (G.sample.prod uniform) := by
  have := Game.sample_prob h
  exact Integrable.of_bound ((hg.measurable.comp (Game.measurable_W hf hfb j)).ite
    (measurableSet_setOfPred.mpr (Game.measurable_H hr hrb j))
    measurable_const).aestronglyMeasurable K (.of_forall (due_bound hf hfb j hK))

theorem pay_sub (h : G.bounded B) {R F : Game} (hr : R.bounded BR) (hrb : R.bonus = 0)
    (hf : F.bounded BF) (hfb : F.bonus = 0) (j : ℕ) {g k : ℝ → ℝ}
    (hg : Continuous g) (hk : Continuous k) {K L : ℝ}
    (hK : ∀ x ≥ 0, |g x| ≤ K) (hL : ∀ x ≥ 0, |k x| ≤ L) :
    pay G R F j (fun x => g x - k x) = pay G R F j g - pay G R F j k := by
  have := Game.sample_prob h
  have hi := due_int h hr hrb hf hfb j hg hK
  have hj := due_int h hr hrb hf hfb j hk hL
  rw [as_due,as_due,as_due,← integral_sub hi.integral_prod_left hj.integral_prod_left]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae,hj.prod_right_ae] with w hw hw'
  rw [← integral_sub hw hw']
  apply integral_congr_ae
  filter_upwards with t
  unfold due
  split <;> simp

theorem pay_gain (h : G.bounded B) (hb : G.bonus = 0) (j : ℕ)
    (μ : Law) [IsFiniteMeasure μ] (hi : Integrable id μ) :
    pay G G G j (gain μ) = ∫ x, G.A j x ∂μ := by
  have := Game.sample_prob h
  let f (z : Sample × ℝ) (x : ℝ) := due G G j (fun p => pos (x-p)) z
  have hI : Integrable (Function.uncurry f) ((G.sample.prod uniform).prod μ) := by
    refine (hi.comp_snd _).mono ?_ ?_
    · have hme : Measurable (fun z : (Sample × ℝ) × ℝ =>
          pos (z.2 - G.W j (max 0 (min 1 z.1.2)) z.1.1)) :=
        (measurable_snd.sub ((Game.measurable_W h hb j).comp measurable_fst)).max measurable_const
      exact (hme.ite (measurableSet_setOfPred.mpr
        ((Game.measurable_H h hb j).comp measurable_fst)) measurable_const).aestronglyMeasurable
    · filter_upwards with z
      refine due_bound h hb j (g:=fun p => pos (z.2-p)) (K:=‖z.2‖) ?_ z.1
      intro p hp
      rw [abs_of_nonneg (show 0 ≤ pos (z.2-p) from le_max_right _ _),Real.norm_eq_abs]
      exact max_le ((sub_le_self _ hp).trans (le_abs_self _)) (abs_nonneg _)
  have he : pay G G G j (gain μ) =
      ∫ z, ∫ x, f z x ∂μ ∂G.sample.prod uniform := by
    rw [as_due,integral_prod (fun z => ∫ x, f z x ∂μ) hI.integral_prod_left]
    apply integral_congr_ae
    filter_upwards with w
    apply integral_congr_ae
    filter_upwards with t
    unfold f due
    split <;> simp [gain]
  rw [he,integral_integral_swap hI]
  apply integral_congr_ae
  filter_upwards [hI.prod_left_ae] with x hx
  rw [integral_prod (fun z => f z x) hx,Game.A]
  apply integral_congr_ae
  filter_upwards with w
  rw [intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [f,due,G.W_clamp j w (Ioc_subset_Icc_self ht),ind]
  split <;> simp

end Sharp.PS.Trial
