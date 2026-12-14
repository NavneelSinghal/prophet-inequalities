module

public import ProphetSecretary.Proofs.Games.PercentileCalClock
public import ProphetSecretary.Proofs.Games.TrialRestorePayPoint

import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Sharp.Cloud Topology
namespace Sharp.PS.Percentile
open Game
variable {G : Game} {E : Normal} {i j : ℕ} {B x y s t : ℝ}

/-! Calibration bounds the probability R of selecting an inserted
amount between its survival-weighted eligibility and the probability
that the regular amount on label i is strictly smaller. -/

theorem rank_upper (h : E.valid) (hi : i ∈ E.G.active) (hj : j ∈ E.G.indices)
    (hji : j ≠ i+1) (hx : x ∈ Ioo 0 y) (hs : supports (E.G.marks j) x) (hc : 0 < c) :
    E.G.R j x ≤ c*(E.G.law i).real (Iio y) := by
  have hb := h.2.2.2.1
  have := sample_prob hb
  have := (hb.2.2.1 i hi).1.1
  have ha := h.2.2.2.2.2.1
  rw [(ha.2.2.1 j hj x hx.1 hs).1]
  apply mul_le_mul_of_nonneg_left _ hc.le
  refine ENNReal.toReal_mono (measure_ne_top _ _)
    (le_trans (measure_mono_ae ?_) ((mark_marginal hb i hi).measure_preimage_le _))
  filter_upwards [amounts_bounded hb] with w hw he
  let T := {e ∈ E.G.events w | j = 0 ∨ source e ≠ j}
  have hm : BddAbove (insert 0 (amount '' T)) := by
    refine ⟨E.G.V,?_⟩
    rintro a (rfl | ⟨e,he,rfl⟩)
    · exact hb.1
    exact hw _ he.1
  have hle : (w.1 i).2 ≤ E.G.rivals j w := le_csSup hm
    (Or.inr ⟨readEvent w (.inl i),⟨Or.inl ⟨i,hi,rfl⟩,Or.inr hji.symm⟩,rfl⟩)
  exact (hle.trans_lt he).trans hx.2

def accepts (G : Game) (j : ℕ) (x : ℝ) (z : Sample × ℝ) :=
  ind (G.H j z.2 z.1 ∧ G.W j (max 0 (min 1 z.2)) z.1 < x)

theorem accepts_int (h : G.bounded B) (hb : G.bonus = 0) (j : ℕ) (x : ℝ) :
    Integrable (accepts G j x) (G.sample.prod uniform) := by
  have := sample_prob h
  have hm : Measurable (accepts G j x) := meas_ind
    ((measurableSet_setOfPred.mpr (measurable_H h hb j)).inter
      (measurableSet_lt (measurable_W h hb j) measurable_const))
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun z => ?_)
  unfold accepts ind
  split <;> simp

theorem R_integral (h : G.bounded B) (hb : G.bonus = 0) (j : ℕ) (x : ℝ) :
    G.R j x = ∫ t, ∫ w, accepts G j x (w,t) ∂G.sample ∂uniform := by
  have := sample_prob h
  have hi := accepts_int h hb j x
  rw [← integral_prod_symm _ hi,integral_prod _ hi,Game.R]
  apply integral_congr_ae
  filter_upwards with w
  rw [intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [accepts,W_clamp _ _ _ (Ioc_subset_Icc_self ht)]

theorem R_bound (h : G.finiteUnit) (hi : i ∈ G.active) (j : ℕ) (x : ℝ)
    (ht : t ∈ Icc 0 1) :
    G.expiryProb * (t*eligibility G i j x (1-t)) ≤ ∫ w, accepts G j x (w,t) ∂G.sample := by
  obtain ⟨B,hb⟩ := h.1.1
  have hw := Restore.W_meas_at hb h.1.2.1 j ht
  have hm : MeasurableSet {w | G.W j t w < x} := measurableSet_lt hw measurable_const
  have hh := Restore.conditional_bound hb h.1.2.1 h.2.2 rfl j ht
    (g:=fun v => ind (v < x)) (K:=1) (meas_ind hm) (by intro w;unfold ind;split <;> simp)
  have he := after_clock hb hi j x (show 1-t ∈ Icc (0:ℝ) 1 from
    ⟨sub_nonneg.mpr ht.2,sub_le_self 1 ht.1⟩)
  rw [sub_sub_cancel] at he
  rw [← ind_integral G hm] at he
  refine (mul_le_mul_of_nonneg_left he measureReal_nonneg).trans (hh.trans_eq ?_)
  apply integral_congr_ae
  filter_upwards with w
  simp only [accepts,W_clamp _ _ _ ht,ind]
  split_ifs <;> tauto


theorem rank_lower (h : G.finiteUnit) (hi : i ∈ G.active) (j : ℕ) (x : ℝ) :
    G.expiryProb * (∫ s in (0:ℝ)..1, (1-s)*eligibility G i j x s) ≤ G.R j x := by
  obtain ⟨B,hb⟩ := h.1.1
  have := sample_prob hb
  have hi' := accepts_int hb h.1.2.1 j x
  let f (s : ℝ) := (1-s)*eligibility G i j x s
  have hf : IntervalIntegrable f volume 0 1 :=
    (eligibility_int hb h.1.2.1 i j x).continuousOn_mul (by fun_prop)
  have hc : IntervalIntegrable (fun t => f (1-t)) volume 0 1 := by
    simpa only [sub_zero,sub_self] using (hf.comp_sub_left 1).symm
  have he := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1) f 1
  rw [sub_self,sub_zero] at he
  change G.expiryProb * (∫ s in (0:ℝ)..1, f s) ≤ _
  rw [← he,intervalIntegral.integral_of_le zero_le_one,← integral_const_mul,
    R_integral hb h.1.2.1]
  apply integral_mono_ae (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hc).const_mul _)
    hi'.integral_prod_right
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [f,sub_sub_cancel]
  exact R_bound h hi j x (Ioc_subset_Icc_self ht)

end Sharp.PS.Percentile
