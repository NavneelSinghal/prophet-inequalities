module

public import ProphetSecretary.Proofs.Games.SmallData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Small
open Game


/- Pending labels in the small-amount perturbation lemma. The weighted
sum of the pending labels has mean s times the sum of the weights. We
charge sε for each pending label in the finite prefix, enough to cover
the entire bad event if even one such label is present. -/

variable {F G : Game} {B b s ε u : ℝ} {a : F.active → ℝ}

def left (s : ℝ) (i : ℕ) := {w : Sample | 1-s < (w.1 i).1}

def total (F : Game) (s : ℝ) (a : F.active → ℝ) (w : Sample) :=
  ∑' i : F.active, (left s i).indicator (fun _ => a i) w

private theorem left_mass (h : F.bounded B) (hs : s ∈ Icc (0:ℝ) 1) (i : F.active) :
    F.sample.real (left s i) = s := by
  have := (h.2.2.1 i i.property).1.1
  have hp : MeasurePreserving (fun w : Sample => (w.1 i).1) F.sample uniform :=
    measurePreserving_fst.comp (label_marginal h i i.property)
  have he : F.sample (left s i) = uniform (Ioi (1-s)) :=
    hp.measure_preimage measurableSet_Ioi.nullMeasurableSet
  rw [measureReal_def,he,uniform,Measure.restrict_apply measurableSet_Ioi,inter_comm,
    Ioc_inter_Ioi,max_eq_right (sub_nonneg.mpr hs.2),Real.volume_Ioc,
    sub_sub_cancel,ENNReal.toReal_ofReal hs.1]

theorem total_sum (ha : Summable a) (s : ℝ) (w : Sample) :
    Summable fun i : F.active => (left s i).indicator (fun _ => a i) w :=
  ha.indicator {i : F.active | w ∈ left s i}

theorem total_nn (ha : ∀ i, 0 ≤ a i) (s : ℝ) (w : Sample) : 0 ≤ total F s a w :=
  tsum_nonneg fun i => indicator_nonneg (fun _ _ => ha i) _

theorem total_mean (h : F.bounded B) (hs : s ∈ Icc (0:ℝ) 1)
    (ha : ∀ i, 0 ≤ a i) (hi : Summable a) :
    Integrable (total F s a) F.sample ∧
      (∫ w, total F s a w ∂F.sample) = s * ∑' i, a i := by
  have := sample_prob h
  let f (i : F.active) := (left s i).indicator (fun _ => a i)
  have hm (i : F.active) : MeasurableSet (left s i) :=
    measurableSet_lt measurable_const ((measurable_pi_apply i.val).comp measurable_fst).fst
  have hn (i : F.active) (w : Sample) : 0 ≤ f i w :=
    indicator_nonneg (fun _ _ => ha i) _
  have hf (i : F.active) : Integrable (f i) F.sample := (integrable_const _).indicator (hm i)
  have he (i : F.active) : (∫ w, f i w ∂F.sample) = s * a i := by
    rw [show f i = _ from rfl,integral_indicator_const _ (hm i),left_mass h hs,smul_eq_mul]
  constructor
  · have hme : Measurable (total F s a) :=
      Measurable.tsum (fun i => (measurable_const.indicator (hm i) : Measurable (f i)))
    refine Integrable.of_bound hme.aestronglyMeasurable (∑' i, a i) ?_
    filter_upwards with w
    rw [Real.norm_of_nonneg (total_nn ha s w)]
    refine (total_sum hi s w).tsum_le_tsum (fun i => ?_) hi
    exact indicator_le_self' (fun _ _ => ha i) w
  · have hsum : Summable (fun i => ∫ w, ‖f i w‖ ∂F.sample) := by
      simp_rw [Real.norm_of_nonneg (hn _ _),he]
      exact hi.mul_left s
    refine (integral_tsum_of_summable_integral_norm hf hsum).symm.trans ?_
    simp_rw [he,tsum_mul_left]

theorem high_prob (h : F.Enlarged) (hf : Means F) (hK : F.K₀ ≤ G.K₀)
    (hs : s ∈ Ioc (0:ℝ) 1) (he : 0 < ε) (j m : ℕ)
    (ha : ∀ i, 0 ≤ a i) (hi : Summable a)
    (hp : ∀ i : F.active, (i:ℕ) < m → s*ε ≤ a i)
    (ht : ∀ i : F.active, m ≤ (i:ℕ) → (∫ y, y ∂F.law i) ≤ a i) :
    ε * prob F.sample (fun w => s*(G.K₀+ε) < F.W j (1-s) w) ≤ ∑' i, a i := by
  obtain ⟨B,hB⟩ := h.1
  have := sample_prob hB
  have hs' := Ioc_subset_Icc_self hs
  obtain ⟨hI,hE⟩ := total_mean hB hs' ha hi
  have hc : {w | s*(G.K₀+ε) < F.W j (1-s) w} ⊆ {w | s*ε ≤ total F s a w} := by
    intro w hw
    let S := (F.without j).pending w (1-s)
    have hsum := total_sum hi s w
    by_cases hsmall : ∃ i : F.active, i.val < m ∧ i.val ∈ S
    · obtain ⟨i,hm,hw'⟩ := hsmall
      refine (hp i hm).trans ?_
      have hl := hsum.le_tsum i (fun k _ => indicator_nonneg (fun _ _ => ha k) _)
      rwa [indicator_of_mem (show w ∈ left s i from hw'.2)] at hl
    have hu := upper h hf.1 hf.2 S hs'
    have hsub : (∑' i : F.active, if i.val ∈ S then (∫ y, y ∂F.law i) else 0)
        ≤ total F s a w := by
      have hh : Summable (fun i : F.active => if i.val ∈ S then (∫ y, y ∂F.law i) else 0) :=
        hf.1.indicator {i : F.active | i.val ∈ S}
      refine hh.tsum_le_tsum (fun i => ?_) hsum
      split
      next hS =>
        rw [indicator_of_mem (show w ∈ left s i from hS.2)]
        exact ht i (le_of_not_gt (fun hm => hsmall ⟨i,hm,hS⟩))
      exact indicator_nonneg (fun _ _ => ha i) _
    change s*(G.K₀+ε) < F.W j (1-s) w at hw
    rw [W,sub_sub_cancel] at hw
    have hlu := hw.trans_le (hu.trans (add_le_add (mul_le_mul_of_nonneg_left hK hs.1.le) hsub))
    rw [mul_add] at hlu
    exact (lt_of_add_lt_add_left hlu).le
  apply le_of_mul_le_mul_left _ hs.1
  rw [← mul_assoc,← hE]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hc) (mul_pos hs.1 he).le).trans
    (mul_meas_ge_le_integral_of_nonneg (.of_forall (total_nn ha s)) hI _)

end Sharp.PS.Small
