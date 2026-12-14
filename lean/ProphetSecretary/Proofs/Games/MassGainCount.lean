module

public import ProphetSecretary.Proofs.Games.MassData
public import ProphetSecretary.Proofs.Games.Rate
public import ProphetSecretary.Proofs.Games.SelectLowerCount
public import ProphetSecretary.Proofs.Games.TrialRestorePayPoint
import all ProphetSecretary.Proofs.Games.RaiseLowerClock
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Mass
open Game
variable {E : Normal} {G : Game} {V x z q s t : ℝ} {j : ℕ}

/-! cap.tex:355–379. The no-hit probability bounds the count of
offers above any positive threshold. We use positive thresholds
throughout, adding the threshold to the running reward and then
letting it decrease to zero. -/

theorem count_log (h : G.bounded V) [IsFiniteMeasure G.ν] (hq : 0 < q)
    (he : q = prob G.sample (fun w => G.M w ≤ 0)) (hz : 0 < z) :
    G.count z ≤ log (1/q) := by
  have := sample_prob h
  have hp : q ≤ prob G.sample (fun w => G.M w ≤ z) :=
    he.le.trans (measureReal_mono (fun _ hw => le_trans hw hz.le))
  rw [maximum_cdf h hz.le] at hp
  have hc : G.intensity (Ioi z) = G.ν (Ioi z) + ∑' i : G.active, G.law i (Ioi z) := by
    rw [intensity,add_apply,Measure.sum_apply _ measurableSet_Ioi,
      tsum_subtype G.active (fun i => G.law i (Ioi z))]
    congr 1
    refine tsum_congr fun i => ?_
    by_cases hi : i ∈ G.active
    · simp [hi,Measure.restrict_apply measurableSet_Ioi,inter_eq_left.mpr (Ioi_subset_Ioi hz.le)]
    · simp [hi]
  have hfin := h.2.2.2.2.2 z hz
  rw [hc] at hfin
  obtain ⟨hn,hs⟩ := ENNReal.add_lt_top.mp hfin
  let p := fun i : G.active => (G.law i).real (Ioi z)
  have hl : HasSum p (∑' i : G.active, G.law i (Ioi z)).toReal := by
    rw [ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hs.ne)]
    exact ENNReal.hasSum_toReal hs.ne
  have hu : Multipliable (fun i => 1-p i) := by
    simpa only [sub_eq_add_neg,Function.comp_def] using!
      Real.multipliable_one_add_of_summable hl.summable.neg
  have hb : (∏' i : G.active, (1-p i)) ≤ exp (-(∑' i : G.active, G.law i (Ioi z)).toReal) := by
    refine le_of_tendsto_of_tendsto hu.hasProd
      (continuous_exp.continuousAt.tendsto.comp hl.neg) (.of_forall fun a => ?_)
    change ∏ i ∈ a, (1-p i) ≤ exp (∑ i ∈ a, -p i)
    rw [exp_sum]
    refine Finset.prod_le_prod₀ (fun i _ => sub_nonneg.mpr ?_) (fun i _ => ?_)
    · have := (h.2.2.1 i i.property).1.1
      exact measureReal_le_one
    · linarith only [add_one_le_exp (-p i)]
  have hw := hp.trans (mul_le_mul_of_nonneg_right hb (exp_pos _).le)
  rw [← exp_add,measureReal_def] at hw
  rw [Game.count,measureReal_def,hc,ENNReal.toReal_add hn.ne hs.ne,
    log_div one_ne_zero hq.ne',log_one]
  linarith only [(log_le_iff_le_exp hq).mpr hw]


theorem price_gain (h : G.bounded V) (hb : G.bonus = 0) (hJ : G.J = 1)
    [IsFiniteMeasure G.ν] (hq : 0 < q)
    (he : q = prob G.sample (fun w => G.M w ≤ 0)) (x : ℝ) (hs : s ∈ Icc 0 1) :
    pos (x-Γ V q*s) ≤ ∫ w, pos (x-G.W 0 (1-s) w) ∂G.sample := by
  have := sample_prob h
  have ht : 1-s ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hs.2,sub_le_self 1 hs.1⟩
  have hi := (Raise.fixed_gain h hb 0 x ht).2
  have hh (z : ℝ) (hz : 0 < z) :
      x-Γ V q*s-z ≤ ∫ w, pos (x-G.W 0 (1-s) w) ∂G.sample := by
    obtain ⟨hf,hw⟩ := Select.future_count h hz ht
    rw [sub_sub_cancel] at hw
    let f := fun w => (Select.future G (1-s) w).count z
    have hu : (∫ w, x-(s+z)-V*f w ∂G.sample) ≤
        ∫ w, pos (x-G.W 0 (1-s) w) ∂G.sample := by
      refine integral_mono ((integrable_const _).sub (hf.const_mul V)) hi fun w => ?_
      apply le_trans _ (le_max_left _ _)
      have hh := Select.V_upper (bounded_subset h (G.pending w (1-s))
        (s:=1-(1-s)) (by rw [sub_sub_cancel];exact hs)) hb hz
      have hj : (Select.future G (1-s) w).J = s := by
        simp [Select.future,Game.subset,hJ]
      have hv : G.W 0 (1-s) w ≤ s+z+V*f w := by
        rw [W,show G.without 0 = G by simp [without]]
        exact hh.trans_eq (congrArg (fun y => y+z+V*f w) hj)
      change x-(s+z)-V*f w ≤ x-G.W 0 (1-s) w
      linarith only [hv]
    rw [integral_sub (integrable_const _) (hf.const_mul _),
      integral_const,probReal_univ,one_smul,integral_const_mul,hw] at hu
    unfold Γ
    linarith only [hu,mul_le_mul_of_nonneg_left (count_log h hq he hz) (mul_nonneg h.1 hs.1)]
  refine max_le ?_ (integral_nonneg (fun _ => le_max_right _ _))
  by_contra! hlt
  linarith only [hlt,hh _ (half_pos (sub_pos.mpr hlt))]

theorem clock_average (h : G.bounded V) (hb : G.bonus = 0) (hi : 0 ∈ G.active)
    (j : ℕ) (x : ℝ) (hs : s ∈ Icc 0 1) :
    (1-s) * G.jointGain 0 j x s ≤ ∫ w, pos (x-G.W j (1-s) w) ∂G.sample := by
  have hc : G.change 0 (G.law 0) = G := by simp [change]
  have hw := Raise.clock_gain (μ:=G.law 0) h hi (hc.symm ▸ h) hb j x hs
  rwa [hc] at hw

theorem joint_average (h : G.bounded V) (hb : G.bonus = 0) (j : ℕ) (x : ℝ)
    (hs : s ∈ Icc 0 1) :
    let F := (G.without 1).without j
    G.jointGain 0 j x s = ∫ w, pos (x-F.W 0 (1-s) w) ∂F.sample := by
  intro F
  have hf : F.bounded V := bounded_without (bounded_without h _) _
  have ht : 1-s ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hs.2,sub_le_self 1 hs.1⟩
  rw [Restore.same_price_law h hf hb 0 ht (g:=fun v => pos (x-v)) (by unfold pos;fun_prop)]
  refine integral_congr_ae (.of_forall fun w => congrArg (fun v => pos (x-v)) ?_)
  rw [W,show F.without 0 = F by simp [without],sub_sub_cancel]
  unfold v
  have ha : F.active ⊆ G.active := fun _ hi => hi.1.1
  have hu : F.pending w (1-s) ⊆ F.active := fun _ hi => hi.1
  rw [Game.subset,Game.subset,inter_eq_right.mpr (hu.trans ha),inter_eq_right.mpr hu]
  rfl

end Sharp.PS.Mass

