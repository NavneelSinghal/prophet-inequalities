module

public import ProphetSecretary.Proofs.Games.MassSuccess
public import ProphetSecretary.Proofs.Games.MassAfter
public import ProphetSecretary.Proofs.Games.TrialSurvival
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Eligibility after the distinguished arrival, cap.tex:345–355.
Removing the distinguished label and the trial source, the probability
of no remaining success is at least the no-success probability for
those same sources on a full horizon. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Mass
open Game

variable {E : Normal} {j : ℕ} {s t : ℝ}

private theorem full_value (h : E.valid) (j : ℕ) (hs : s ∈ Icc (0:ℝ) 1) :
    E.G.v (E.ordinary.without j).active s ≤ s + E.G.V*(1-E.qExcept j) := by
  let F := E.ordinary.without j
  let L := E.G.subset F.active s
  have hb := h.2.2.2.1
  have hf : F.bounded E.G.V := bounded_without (bounded_without hb 1) j
  have hl : L.bounded E.G.V := bounded_subset hb _ hs
  have hu : E.G.finiteUnit := ⟨h.1.1,h.2.1,h.2.2.1⟩
  have : IsFiniteMeasure F.ν := ⟨(First.stream_pos hu).1⟩
  have : IsFiniteMeasure L.ν := First.subset_finite hu _ _
  have ha : L.active = F.active :=
    inter_eq_right.mpr (show F.active ⊆ E.G.active from fun _ hi => hi.1.1)
  have he : L.ν.real (Ioi 0) = s * F.ν.real (Ioi 0) := by
    rw [show L = E.G.subset F.active s from rfl,Game.subset,Measure.real,smul_apply,
      smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hs.1]
    rfl
  have hp : E.qExcept j ≤ prob L.sample (fun w => L.M w ≤ 0) := by
    rw [qExcept_eq h j]
    change prob F.sample _ ≤ _
    rw [maximum_cdf hf le_rfl,maximum_cdf hl le_rfl,he,ha]
    have hn : 0 ≤ ∏' i : F.active, (1-(F.law i).real (Ioi 0)) := by
      have hh := show 0 ≤ prob F.sample (fun w => F.M w ≤ 0) from measureReal_nonneg
      rw [maximum_cdf hf le_rfl] at hh
      exact nonneg_of_mul_nonneg_left hh (exp_pos _)
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (neg_le_neg (mul_le_of_le_one_left measureReal_nonneg hs.2))) hn
  refine (value_le hl h.1.1.2.1).trans ?_
  rw [show L.J = s from (congrArg (s*·) h.2.1).trans (mul_one s)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_left hp 1) hb.1)

theorem after_price (h : E.valid) (j : ℕ) (ht : t ∈ Icc (0:ℝ) 1)
    {w : Sample} (hw : (w.1 0).1 ≤ t) :
    E.G.W j t w ≤ (1-t) + E.G.V*(1-E.qExcept j) := by
  have hs : 1-t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2,sub_le_self 1 ht.1⟩
  refine le_trans (v_mono h.2.2.2.1 hs ?_) (full_value h j hs)
  intro k hk
  refine ⟨⟨hk.1.1,?_⟩,hk.1.2⟩
  intro he
  have : k = 0 := Nat.succ.inj he
  subst k
  exact hw.not_gt hk.2

private def takes (E : Normal) (j : ℕ) (z : Sample × ℝ) :=
  E.G.H j z.2 z.1 ∧ E.G.W j (max 0 (min 1 z.2)) z.1 < E.a ∧ (z.1.1 0).1 < z.2

private theorem takes_meas (h : E.valid) (j : ℕ) :
    MeasurableSet {z | takes E j z} :=
  after_meas h j

private theorem fixed_clock (h : E.valid) (hj : j ∈ E.ordinary.indices)
    (ht : t ∈ Icc (0:ℝ) 1) (hu : 1-cutoff E.a E.G.V (E.qExcept j) < t) :
    E.G.α j * t ≤ ∫ w, ind (takes E j (w,t)) ∂E.G.sample := by
  have hb := h.2.2.2.1
  have := sample_prob hb
  have hi : 0 ∈ E.G.active := h.2.2.2.2.2.2.2.1
  have := (hb.2.2.1 0 hi).1.1
  have mp : MeasurePreserving (fun w : Sample => (w.1 0).1) E.G.sample uniform :=
    measurePreserving_fst.comp (label_marginal hb 0 hi)
  have he : ∀ᵐ w ∂E.G.sample, (w.1 0).1 ≠ t := by
    refine mp.quasiMeasurePreserving.ae (show ∀ᵐ x ∂uniform, x ≠ t from ?_)
    rw [ae_iff]
    simp [uniform]
  let A := {d : ℕ → Bool | d 0 = false}
  have ha (w : Sample) : E.G.observedPending j t w ∈ A ↔ (w.1 0).1 ≤ t := by
    simp [A,observedPending,pending,without,hi,(Contact.index hj).2]
  have hp : prob E.G.sample (fun w => E.G.observedPending j t w ∈ A) = t := by
    have H := mp.measureReal_preimage (s := Iic t) measurableSet_Iic.nullMeasurableSet
    rw [uniform,measureReal_restrict_apply measurableSet_Iic,inter_comm,Ioc_inter_Iic,
      min_eq_right ht.2,Real.volume_real_Ioc_of_le ht.1,sub_zero] at H
    exact (measureReal_congr (.of_forall ha)).trans H
  have hm : MeasurableSet {w | takes E j (w,t)} := measurable_prodMk_right (takes_meas h j)
  have H := Survival.conditional hb j ht A
  rw [hp] at H
  refine H.trans ?_
  change _ ≤ ∫ w, {w | takes E j (w,t)}.indicator (1 : Sample → ℝ) w ∂E.G.sample
  rw [integral_indicator_one hm]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [he] with w hw hx
  have hwt := (ha w).mp hx.1
  have hl : 1-t < E.a-E.G.V*(1-E.qExcept j) := by
    have hh := (sub_lt_comm.mp hu).trans_le (min_le_right _ _)
    exact (lt_max_iff.mp hh).resolve_right (sub_nonneg.mpr ht.2).not_gt
  change takes E j (w,t)
  simp only [takes,W_clamp _ _ _ ht]
  exact ⟨hx.2,(after_price h j ht hwt).trans_lt (by linarith only [hl]),hwt.lt_of_ne hw⟩

theorem eligibility (h : E.valid) (hj : j ∈ E.ordinary.indices) :
    E.G.α j * B E.a E.G.V (E.qExcept j) ≤ after E j := by
  have := sample_prob h.2.2.2.1
  let u := cutoff E.a E.G.V (E.qExcept j)
  have hu : u ∈ Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_right _ _),min_le_left _ _⟩
  let f := (Ioi (1-u)).indicator (fun t => E.G.α j * t)
  have he : (∫ t, f t ∂uniform) = E.G.α j * B E.a E.G.V (E.qExcept j) := by
    change _ = _ * (u-u^2/2)
    unfold f
    rw [uniform,setIntegral_indicator measurableSet_Ioi,Ioc_inter_Ioi,
      max_eq_right (sub_nonneg.mpr hu.2),← intervalIntegral.integral_of_le (sub_le_self 1 hu.1),
      intervalIntegral.integral_const_mul,integral_id]
    ring
  rw [← he,after_integral h j]
  have ht : ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  refine integral_mono_of_nonneg ?_ (after_int h j).integral_prod_right ?_
  · filter_upwards [ht] with t ht'
    exact indicator_nonneg (fun _ hx => mul_nonneg measureReal_nonneg
      ((sub_nonneg.mpr hu.2).trans (le_of_lt hx))) _
  filter_upwards [ht] with t ht'
  by_cases hx : 1-u < t
  · rw [show f t = E.G.α j * t from indicator_of_mem hx _]
    exact fixed_clock h hj (Ioc_subset_Icc_self ht') hx
  · rw [show f t = 0 from indicator_of_notMem hx _]
    exact integral_nonneg fun _ => by unfold ind; split <;> simp

end Sharp.PS.Mass

