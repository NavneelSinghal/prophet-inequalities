module

public import ProphetSecretary.Proofs.Games.RaiseData
import Mathlib.Tactic.Linarith

/-! With two independent samples, compress one set of clocks into
the early interval and preserve the late clocks of the other sample.
The combined pending set contains both smaller pending sets. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Percentile
open Game Survival

variable {G : Game} {B : ℝ}


private def priceAt (G : Game) (i j : ℕ) (s : ℝ) (w : Sample) :=
  G.v (((G.without (i+1)).without j).pending w (1-s)) s

private theorem priceAt_meas (h : G.bounded B) (hb : G.bonus = 0)
    (i j : ℕ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    Measurable (priceAt G i j s) := by
  let D (w : Sample) (k : ℕ) := k+1 ≠ i+1 ∧ k+1 ≠ j ∧ 1-s < (w.1 k).1
  have hm : Measurable D := Measurable.of_eval fun k => Measurable.and measurable_const
    (Measurable.and measurable_const (measurableSet_setOfPred.mp (measurableSet_lt
      measurable_const ((measurable_pi_apply k).comp measurable_fst).fst)))
  have he (w : Sample) : ((G.without (i+1)).without j).pending w (1-s) =
      {k ∈ G.active | D w k} := by
    ext k
    simp [Game.pending,without,D,and_assoc]
  unfold priceAt
  simp_rw [he]
  simpa only [Function.comp_def,min_eq_right hs.2,max_eq_right hs.1] using
    (Cut.measurable_v h hb).comp (hm.prodMk (measurable_const (a:=s)))

private theorem path_prices (h : G.bounded B) (i j : ℕ) {s u : ℝ}
    (hs : 0 < s) (hu : 0 < u) (hsu : s+u ≤ 1) (z : Sample × Sample) :
    priceAt G i j s z.1 ≤ priceAt G i j (s+u) (path (1-u) z) ∧
    priceAt G i j u z.2 ≤ priceAt G i j (s+u) (path (1-u) z) := by
  have ht : 0 < 1-u := by linarith
  have ht' : 1-(s+u) < 1-u := by linarith
  have ht'' : 1-(s+u) ≤ (1-u)*(1-s) := by linarith [mul_nonneg hu.le hs.le]
  have hv : s+u ∈ Ioc (0:ℝ) 1 := ⟨add_pos hs hu,hsu⟩
  unfold priceAt
  constructor
  · refine (time_mono h _ (show s ∈ Ioc (0:ℝ) 1 from ⟨hs,by linarith⟩) hv
      (le_add_of_nonneg_right hu.le)).trans (v_mono h (Ioc_subset_Icc_self hv) ?_)
    rintro k ⟨hk,hl⟩
    refine ⟨hk,?_⟩
    change 1-(s+u) < compress (1-u) ((z.1.1 k).1,(z.2.1 k).1)
    unfold compress
    split
    next hc => exact ht'.trans hc
    next => exact ht''.trans_lt (mul_lt_mul_of_pos_left hl ht)
  · refine (time_mono h _ (show u ∈ Ioc (0:ℝ) 1 from ⟨hu,by linarith⟩) hv
      (le_add_of_nonneg_left hs.le)).trans (v_mono h (Ioc_subset_Icc_self hv) ?_)
    rintro k ⟨hk,hl⟩
    refine ⟨hk,?_⟩
    change 1-(s+u) < compress (1-u) ((z.1.1 k).1,(z.2.1 k).1)
    rw [compress,ite_eq_left hl]
    exact ht'.trans hl

theorem coupling (h : G.finiteUnit) (i j : ℕ) (x s u : ℝ)
    (hs : 0 < s) (hu : 0 < u) (hsu : s+u ≤ 1) :
    G.jointGain i j x (s+u) ≤
      prob G.sample (fun w => G.v (((G.without (i+1)).without j).pending w (1-u)) u < x) *
        G.jointGain i j x s := by
  obtain ⟨B,hb⟩ := h.1.1
  have := sample_prob hb
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.le,by linarith⟩
  have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.le,by linarith⟩
  let g (t : ℝ) (w : Sample) := pos (x-priceAt G i j t w)
  have hm (t : ℝ) (ht : t ∈ Icc 0 1) : Measurable (g t) :=
    (measurable_const.sub (priceAt_meas hb h.1.2.1 i j ht)).max measurable_const
  have hi : Integrable (g s) G.sample := by
    refine Integrable.of_bound (hm s hs').aestronglyMeasurable |x| (.of_forall fun w => ?_)
    have hv := wait_le_V (bounded_subset hb (((G.without (i+1)).without j).pending w (1-s)) hs')
    change s * G.J + G.bonus ≤ priceAt G i j s w at hv
    rw [h.2.1,h.1.2.1,mul_one,add_zero] at hv
    rw [Real.norm_of_nonneg (show 0 ≤ g s w from le_max_right _ _)]
    exact max_le ((sub_le_self _ (hs.le.trans hv)).trans (le_abs_self x)) (abs_nonneg x)
  let A := {w | priceAt G i j u w < x}
  have hA : MeasurableSet A :=
    measurableSet_lt (priceAt_meas hb h.1.2.1 i j hu') measurable_const
  let f := A.indicator (fun _ => (1:ℝ))
  have hI : Integrable f G.sample := (integrable_const _).indicator hA
  have he : G.sample.real A * G.jointGain i j x s =
      ∫ z : Sample × Sample, g s z.1 * f z.2 ∂G.sample.prod G.sample := by
    unfold f
    rw [integral_prod_mul,integral_indicator_const _ hA,smul_eq_mul,mul_one,mul_comm]
    rfl
  have hp := path_map hb (show 1-u ∈ Ioc (0:ℝ) 1 from ⟨by linarith,sub_le_self 1 hu.le⟩)
  change (∫ w, g (s+u) w ∂G.sample) ≤ G.sample.real A * G.jointGain i j x s
  rw [← integral_pull hp (hm _ ⟨(add_pos hs hu).le,hsu⟩),he]
  apply integral_mono_of_nonneg (.of_forall fun _ => le_max_right _ _) (hi.mul_prod hI)
  filter_upwards with z
  obtain ⟨hl,hr⟩ := path_prices hb i j hs hu hsu z
  by_cases ha : z.2 ∈ A
  · unfold f
    rw [indicator_of_mem ha,mul_one]
    exact max_le_max (sub_le_sub_left hl x) le_rfl
  · unfold f
    rw [indicator_of_notMem ha,mul_zero]
    exact max_le (sub_nonpos.mpr ((le_of_not_gt ha).trans hr)) le_rfl

end Sharp.PS.Percentile
