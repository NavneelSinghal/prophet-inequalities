module

public import ProphetSecretary.Proofs.Games.PercentileWaitFinite
public import ProphetSecretary.Proofs.Games.PercentileWaitLaw
public import ProphetSecretary.Proofs.Games.FirstReachLaw
public import ProphetSecretary.Proofs.Games.Pending
import Mathlib.Tactic.Linarith

/-! Extend the waiting inequality to countably many pending labels.
The continuation value changes uniformly little if labels beyond the
cutoff are removed from the pending set. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Percentile
open Game

variable {G : Game} {i j : ℕ} {B x s t u : ℝ}

private def front (G : Game) (i j n : ℕ) :=
  (Finset.range n).filter (fun k => k ∈ ((G.without (i+1)).without j).active)

private theorem front_sub (G : Game) (i j n : ℕ) : (front G i j n : Set ℕ) ⊆ G.active :=
  fun _ hk => (Finset.mem_filter.mp hk).2.1.1

private theorem front_average (h : G.bounded B) (A : Finset ℕ)
    (x : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
    Flow.average A (shortfall G x) s =
      ∫ w, pos (x-G.v {k ∈ (A : Set ℕ) | 1-s < (w.1 k).1} s) ∂G.sample := by
  rw [pending_average h A hs (fun T => pos (x - G.v T s))]
  unfold Flow.average
  exact Finset.sum_congr rfl fun _ _ => rfl

private theorem wait_limit (h : G.bounded B) (hb : G.bonus = 0)
    (i j : ℕ) (x : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
    Tendsto (fun n => Flow.average (front G i j n) (shortfall G x) s) atTop
      (𝓝 (G.jointGain i j x s)) := by
  let A (n : ℕ) := front G i j n
  let F (z : Set ℕ) := pos (x-G.v z s)
  let T (w : Sample) := ((G.without (i+1)).without j).pending w (1-s)
  let P (n : ℕ) (w : Sample) := {k ∈ (A n : Set ℕ) | 1-s < (w.1 k).1}
  have := sample_prob h
  have ht := Ioc_subset_Icc_self hs
  have he (n : ℕ) : Flow.average (front G i j n) (shortfall G x) s =
      ∫ w, F (P n w) ∂G.sample := front_average h (A n) x hs
  simp_rw [he]
  change Tendsto (fun n => ∫ w, F (P n w) ∂G.sample) atTop (𝓝 (∫ w, F (T w) ∂G.sample))
  refine tendsto_integral_of_dominated_convergence (fun _ => |x|)
    (fun n => (pending_integrable h (A n) s F).aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro n
    refine .of_forall fun w => ?_
    have hw := wait_le_V (bounded_subset h (P n w) ht)
    change s*G.J + G.bonus ≤ G.v (P n w) s at hw
    rw [hb,add_zero] at hw
    rw [Real.norm_of_nonneg (show 0 ≤ F _ from le_max_right _ _)]
    exact max_le ((sub_le_self _ ((mul_nonneg hs.1.le h.2.1).trans hw)).trans
      (le_abs_self x)) (abs_nonneg x)
  · refine .of_forall fun w => ?_
    have hlim : Tendsto (fun n => G.v (P n w) s) atTop (𝓝 (G.v (T w) s)) := by
      have hl : Tendsto (fun n => G.v (T w) s - Cut.error G n) atTop (𝓝 (G.v (T w) s)) := by
        simpa using (Cut.error_limit h).const_sub (G.v (T w) s)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ ?_
      · intro n
        have ha : (Cut.cut G n).active ∩ P n w = (Cut.cut G n).active ∩ T w := by
          ext k
          by_cases hk : k < n <;> simp [Cut.cut,P,T,A,front,pending,hk]
        have hv : (Cut.cut G n).v (T w) s = (Cut.cut G n).v (P n w) s := by
          simp only [v,Game.subset,ha]
        exact (sub_le_iff_le_add.mpr (Cut.v_estimate h hb (T w) ht n).2).trans
          (hv.le.trans (Cut.v_estimate h hb (P n w) ht n).1)
      · exact fun n => v_mono h ht fun _ hk => ⟨(Finset.mem_filter.mp hk.1).2,hk.2⟩
    exact (hlim.const_sub x).max (tendsto_const_nhds (x:=(0:ℝ)))

theorem wait_ratio_mono (h : G.finiteUnit) (i j : ℕ) (x u s : ℝ)
    (hu : 0 < u) (hus : u < s) (hs : s ≤ 1) :
    G.jointGain i j x s * pos (x-u) ≤ G.jointGain i j x u * pos (x-s) := by
  obtain ⟨B,hb⟩ := h.1.1
  have hs' : s ∈ Ioc (0:ℝ) 1 := ⟨hu.trans hus,hs⟩
  have hu' : u ∈ Ioc (0:ℝ) 1 := ⟨hu,hus.le.trans hs⟩
  rcases le_or_gt x s with hx|hx
  · have he : G.jointGain i j x s = 0 := by
      have hv (S : Set ℕ) : pos (x-G.v S s) = 0 := by
        have hw := wait_le_V (bounded_subset hb S (Ioc_subset_Icc_self hs'))
        change s*G.J + G.bonus ≤ G.v S s at hw
        rw [h.2.1,h.1.2.1,mul_one,add_zero] at hw
        exact max_eq_right (sub_nonpos.mpr (hx.trans hw))
      simp only [jointGain,hv,integral_zero]
    rw [he,pos,pos,max_eq_right (sub_nonpos.mpr hx),mul_zero,zero_mul]
  have hr : Flow.regular G B :=
    ⟨hb,h.1.2.1,by rw [h.2.1]; exact one_pos,(First.stream_pos h).1,
      (First.stream_pos h).2.and (hb.2.2.2.1.mono fun _ hy => hy.2)⟩
  rw [pos,pos,max_eq_left (sub_nonneg.mpr (hus.trans hx).le),max_eq_left (sub_nonneg.mpr hx.le)]
  exact le_of_tendsto_of_tendsto ((wait_limit hb h.1.2.1 i j x hs').mul_const (x-u))
    ((wait_limit hb h.1.2.1 i j x hu').mul_const (x-s))
    (.of_forall fun n => average_wait hr h.2.1 (front_sub G i j n) hu hus hs hx)

end Sharp.PS.Percentile
