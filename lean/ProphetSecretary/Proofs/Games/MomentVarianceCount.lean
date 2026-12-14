module

public import ProphetSecretary.Proofs.Games.MomentVarianceData
public import ProphetSecretary.Proofs.Games.Early
public import ProphetSecretary.Proofs.Games.CalMinimum
public import ProphetSecretary.Proofs.Games.FirstReachLaw
public import ProphetSecretary.Proofs.Games.FirstStream
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Moment
open Game

variable {E : Normal} {G : Game} {h : ℝ} {μ : Law} {j : ℕ}

namespace Count

/-- Decompose the tail of the intensity into one term per trial, with the
stream at index zero and the active labels at their successor indices. -/
theorem tails (hf : G.finiteCount) {u : ℝ} (hu : 0 ≤ u) :
    HasSum (fun j : G.indices => (G.marks j.val).real (Ioi u)) (G.count u) := by
  have he : (∑' j : G.indices, G.marks j.val (Ioi u)) = G.intensity (Ioi u) := by
    rw [tsum_subtype G.indices (fun i => G.marks i (Ioi u)),
      tsum_eq_zero_add' CompleteLattice.summable, intensity, add_apply,
      Measure.sum_apply _ measurableSet_Ioi, indicator_of_mem (show 0 ∈ G.indices from
        Or.inl rfl), marks]
    congr 1
    refine tsum_congr fun i => ?_
    by_cases hi : i ∈ G.active
    · simp [indices,hi,marks,Measure.restrict_apply measurableSet_Ioi,
        inter_eq_left.mpr (Ioi_subset_Ioi hu)]
    · simp [indices,hi]
  have ht : G.intensity (Ioi u) < ⊤ := (measure_mono (Ioi_subset_Ioi hu)).trans_lt hf
  unfold Game.count Measure.real
  rw [← he, ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top (he.trans_ne ht.ne))]
  exact ENNReal.hasSum_toReal (he.trans_ne ht.ne)

theorem max_tail {B : ℝ} (hb : G.bounded B) (hf : G.finiteCount) {u : ℝ} (hu : 0 ≤ u) :
    prob G.sample (fun w => u < G.M w) ≤ G.count u := by
  have ht : G.intensity (Ioi u) < ⊤ := (measure_mono (Ioi_subset_Ioi hu)).trans_lt hf
  apply ENNReal.toReal_mono ht.ne
  have h := measure_early_le hb hu 1
  have hu' : uniform (Iic 1) ≤ 1 := prob_le_one
  refine le_trans ?_ (h.trans (mul_le_of_le_one_left zero_le hu'))
  apply measure_mono_ae
  filter_upwards [times_ae hb] with w hw hp
  by_contra hn
  exact (show u < G.M w from hp).not_ge (M_le_of_forall hu (fun e he =>
    le_of_not_gt fun h => hn ⟨e,he,(hw e he).2,h⟩))

end Count


theorem sum_tail (hE : E.valid) (hh : 0 ≤ h) :
    ∃ L : ℝ, HasSum (fun j : E.G.indices =>
      2*c*(∫ u in (0:ℝ)..h, (E.G.marks j.val).real (Ioi u) * E.G.excess 0 u)) L ∧
      2*c*(∫ u in (0:ℝ)..h, prob E.G.sample (fun w => u < E.G.M w) * E.G.excess 0 u) ≤ L := by
  let G := E.G
  have hb : G.bounded G.V := hE.2.2.2.1
  have hf : G.finiteCount := hE.2.2.1
  have := sample_prob hb
  have he : Continuous (G.excess 0) := Cal.excess_continuous hb 0
  have hm (ν : Law) : Measurable (fun u => ν.real (Ioi u)) :=
    (show Antitone (fun u => ν (Ioi u)) from fun _ _ h => measure_mono
      (Ioi_subset_Ioi h)).measurable.ennreal_toReal
  have he0 (u : ℝ) : 0 ≤ G.excess 0 u := integral_nonneg (fun _ => le_max_right _ _)
  have he1 {u : ℝ} (hu : u ∈ Ioc 0 h) : G.excess 0 u ≤ h := by
    rw [excess,show G.rivals 0 = G.M by funext w; simp [rivals,M]]
    refine le_trans (integral_mono_of_nonneg (.of_forall fun _ => le_max_right _ _)
      (integrable_const h) ?_) (by simp)
    filter_upwards with w
    exact max_le ((sub_le_self _ (G.M_nonneg w)).trans hu.2) hh
  have hj (j : G.indices) : IsFiniteMeasure (G.marks j.val) := by
    rcases j with ⟨_|i,hj⟩
    · exact ⟨(First.stream_pos (show G.finiteUnit from ⟨hE.1.1,hE.2.1,hf⟩)).1⟩
    · have := (hb.2.2.1 i (by simpa [indices] using hj)).1.1
      change IsFiniteMeasure (G.law i)
      infer_instance
  let D := volume.restrict (Ioc (0:ℝ) h)
  let F (j : G.indices) (u : ℝ) := (G.marks j.val).real (Ioi u) * G.excess 0 u
  let g (u : ℝ) := G.count u * G.excess 0 u
  let M (j : G.indices) := (G.marks j.val).real (Ioi 0) * h
  have hs : HasSum M (G.count 0 * h) := (Count.tails hf le_rfl).mul_right _
  have hi : HasSum (fun j => ∫ u, F j u ∂D) (∫ u, g u ∂D) := by
    refine hasSum_integral_of_dominated_convergence (fun j _ => M j)
      (fun j => ((hm _).mul he.measurable).aestronglyMeasurable) ?_
      (.of_forall fun _ => hs.summable) (integrable_const _) ?_
    · intro j
      have := hj j
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      unfold F
      rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg (he0 u))]
      exact mul_le_mul (measureReal_mono (Ioi_subset_Ioi hu.1.le)) (he1 hu) (he0 u) measureReal_nonneg
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact (Count.tails hf hu.1.le).mul_right _
  simp_rw [intervalIntegral.integral_of_le hh]
  refine ⟨_,hi.mul_left (2*c),mul_le_mul_of_nonneg_left ?_
    (mul_nonneg zero_le_two ((by norm_num : (0:ℝ) ≤ 1/2).trans Finite.half_c))⟩
  let T (u : ℝ) := prob G.sample (fun w => u < G.M w)
  have hmT : Measurable T :=
    (show Antitone T from fun _ _ hu => measureReal_mono fun _ h => hu.trans_lt h).measurable
  have he' : IntegrableOn (G.excess 0) (Ioc 0 h) :=
    he.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hT : Integrable (fun u => T u * G.excess 0 u) D := by
    refine Integrable.bdd_mul he' hmT.aestronglyMeasurable (c := 1) ?_
    exact .of_forall fun _ => by
      unfold T prob
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
  have hg : Integrable g D := by
    refine Integrable.bdd_mul he' (hm G.intensity).aestronglyMeasurable (c := G.count 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Game.count, Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_mono (Ioi_subset_Ioi hu.1.le) hf.ne
  apply integral_mono_ae hT hg
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact mul_le_mul_of_nonneg_right (Count.max_tail hb hf hu.1.le) (he0 u)

end Sharp.PS.Moment
