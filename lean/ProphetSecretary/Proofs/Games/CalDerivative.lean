module

public import ProphetSecretary.Proofs.Games.TrialMeas
public import ProphetSecretary.Proofs.Games.Slope
public import ProphetSecretary.Proofs.Games.Pending
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Cal
open Game


/- The derivative of the trial gain in at.tex:712–744. For each fixed
sample, the trial price crosses a given amount at most once. The pointwise
difference quotients are bounded by one. -/

variable {G : Game} {B : ℝ}

theorem W_strict (h : G.bounded B) (hb : G.bonus = 0) (hJ : 0 < G.J)
    (j : ℕ) (w : Sample) :
    StrictAntiOn (fun t => G.W j t w) (Ioo (0:ℝ) 1) := by
  intro t ht u hu htu
  have hs : (G.without j).pending w u ⊆ (G.without j).pending w t :=
    fun _ hi => ⟨hi.1,htu.trans hi.2⟩
  have ha : (G.without j).pending w t ⊆ G.active := fun _ hi => hi.1.1
  have h₁ : 1-u ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr hu.2,sub_le_self _ hu.1.le⟩
  have h₂ : 1-t ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr ht.2,sub_le_self _ ht.1.le⟩
  exact (v_mono h (Ioc_subset_Icc_self h₁) hs).trans_lt
    (Time.strict h hJ hb _ ha h₁ h₂ (sub_lt_sub_left htu _))

private def valueAt (G : Game) (j : ℕ) (z : Sample × ℝ) :=
  G.W j (max 0 (min 1 z.2)) z.1

private theorem fixed (h : G.bounded B) (hb : G.bonus = 0) (hJ : 0 < G.J)
    (j : ℕ) (x : ℝ) :
    ∀ᵐ z ∂G.sample.prod uniform, x ≠ valueAt G j z := by
  have : NullSingletonClass uniform := by unfold uniform; infer_instance
  refine (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun measurable_const (measurable_W h hb j)).compl).mpr ?_
  refine .of_forall fun w => ?_
  have hs : {t ∈ Ioo (0:ℝ) 1 | x = G.W j t w}.Subsingleton :=
    fun _ ha _ hb' => (W_strict h hb hJ j w).injOn ha.1 hb'.1 (ha.2.symm.trans hb'.2)
  have ht : ∀ᵐ t ∂uniform, t ∈ Ioo (0:ℝ) 1 := by
    rw [uniform,← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [ht,hs.countable.ae_notMem uniform] with t ht hn hx
  change x = G.W j (max 0 (min 1 t)) w at hx
  rw [W_clamp _ _ _ (Ioo_subset_Icc_self ht)] at hx
  exact hn ⟨ht,hx⟩

private def trial (G : Game) (j : ℕ) (x : ℝ) (z : Sample × ℝ) :=
  ind (G.H j z.2 z.1) * pos (x-valueAt G j z)

private def reach (G : Game) (j : ℕ) (x : ℝ) (z : Sample × ℝ) :=
  ind (G.H j z.2 z.1 ∧ valueAt G j z < x)

private theorem measurable_trial (h : G.bounded B) (hb : G.bonus = 0) (j : ℕ) (x : ℝ) :
    Measurable (trial G j x) :=
  (Measurable.ite (measurableSet_setOfPred.mpr (measurable_H h hb j))
    measurable_const measurable_const).mul
      ((measurable_const.sub (measurable_W h hb j)).max measurable_const)

private theorem measurable_reach (h : G.bounded B) (hb : G.bonus = 0) (j : ℕ) (x : ℝ) :
    Measurable (reach G j x) :=
  Measurable.ite ((measurableSet_setOfPred.mpr (measurable_H h hb j)).inter
    (measurableSet_lt (measurable_W h hb j) measurable_const)) measurable_const measurable_const

private theorem trial_int (h : G.bounded B) (hb : G.bonus = 0) (j : ℕ) (x : ℝ) :
    Integrable (trial G j x) (G.sample.prod uniform) := by
  have := sample_prob h
  refine Integrable.of_bound (measurable_trial h hb j x).aestronglyMeasurable (pos x) ?_
  filter_upwards with z
  have h₀ : 0 ≤ valueAt G j z := W_nonneg h hb j _
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  unfold trial ind
  split
  · rw [one_mul,Real.norm_of_nonneg (show 0 ≤ pos (x-valueAt G j z) from le_max_right _ _)]
    exact max_le_max (sub_le_self _ h₀) le_rfl
  · rw [zero_mul,norm_zero]
    exact le_max_right _ _

private theorem trial_lip (G : Game) (j : ℕ) (z : Sample × ℝ) :
    LipschitzOnWith (Real.nnabs 1) (fun x => trial G j x z) univ := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x _ y _
  rw [Real.coe_nnabs,abs_one,one_mul]
  unfold trial ind
  split
  · rw [one_mul,one_mul,Real.dist_eq,Real.dist_eq]
    exact (abs_max_sub_max_le_abs _ _ 0).trans_eq (by rw [sub_sub_sub_cancel_right])
  · simp

private theorem trial_deriv (G : Game) (j : ℕ) (z : Sample × ℝ) {x : ℝ}
    (hx : x ≠ valueAt G j z) :
    HasDerivAt (fun y => trial G j y z) (reach G j x z) x := by
  by_cases hh : G.H j z.2 z.1
  · rcases lt_or_gt_of_ne hx with hl|hu
    · have he : reach G j x z = 0 := by simp [reach,ind,hl.not_gt]
      rw [he]
      apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [eventually_lt_nhds hl] with y hy
      simp [trial,pos,max_eq_right (sub_nonpos.mpr hy.le)]
    · have he : reach G j x z = 1 := by simp [reach,ind,hh,hu]
      rw [he]
      apply ((hasDerivAt_id' x).sub_const (valueAt G j z)).congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds hu] with y hy
      simp [trial,ind,hh,pos,max_eq_left (sub_nonneg.mpr hy.le)]
  · simpa [trial,reach,ind,hh] using hasDerivAt_const x (0:ℝ)

theorem A_deriv (h : G.bounded B) (hb : G.bonus = 0) (hJ : 0 < G.J)
    (j : ℕ) (x : ℝ) : HasDerivAt (G.A j) (G.R j x) x := by
  have := sample_prob h
  have he := hasDerivAt_integral_of_dominated_loc_of_lip (F:=trial G j)
    (F':=reach G j x) (bound:=fun _ => 1) (univ_mem (f:=𝓝 x))
    (.of_forall fun y => (measurable_trial h hb j y).aestronglyMeasurable)
    (trial_int h hb j x) (measurable_reach h hb j x).aestronglyMeasurable
    (.of_forall (trial_lip G j)) (integrable_const _) ((fixed h hb hJ j x).mono
      fun z hz => trial_deriv G j z hz)
  have hA : G.A j = fun y => ∫ z, trial G j y z ∂G.sample.prod uniform := by
    ext y
    rw [integral_prod _ (trial_int h hb j y),Game.A]
    apply integral_congr_ae
    filter_upwards with w
    rw [intervalIntegral.integral_of_le zero_le_one]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [trial,valueAt,G.W_clamp j w (Ioc_subset_Icc_self ht)]
  rw [hA]
  refine he.2.congr_deriv ?_
  rw [integral_prod _ he.1,Game.R]
  apply integral_congr_ae
  filter_upwards with w
  rw [intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [reach,valueAt,G.W_clamp j w (Ioc_subset_Icc_self ht)]

end Sharp.PS.Cal
