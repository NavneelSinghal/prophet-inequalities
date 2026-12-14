module

public import ProphetSecretary.Proofs.Games.TrialShift
import Mathlib.Tactic.Ring

/-! Rounding a label to zero and omitting a stream point have the same
effect on excess over any nonnegative price. Integrate the shift equality
only above the cutoff, where even the stream has finite mass. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Trial
open Flow

variable {G F : Game} {B v ε : ℝ} {μ ν : Law} {j : ℕ}

private def above (n : ℕ) (v : ℝ) :=
  (Ioi (Cut.cutoff n)).indicator (fun x => pos (x-v))

private theorem gain_rounded (μ : Law) (n : ℕ) (hv : 0 ≤ v) :
    gain (rounded μ n) v = ∫ x, above n v x ∂μ := by
  have hm : Measurable (fun x => pos (x-v)) :=
    (measurable_id.sub measurable_const).max measurable_const
  rw [gain,rounded,integral_map (Cut.rnd_meas n).aemeasurable hm.aestronglyMeasurable]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  by_cases hx : Cut.cutoff n < x
  · simp [above,Cut.rnd,hx]
  · simp [above,Cut.rnd,hx,pos,max_eq_right (neg_nonpos.mpr hv)]

private theorem gain_cut_marks (G : Game) (j n : ℕ) (hv : 0 ≤ v) :
    gain ((Cut.cut G n).marks j) v = ∫ x, above n v x ∂G.marks j := by
  cases j with
  | zero => exact (integral_indicator measurableSet_Ioi).symm
  | succ i => exact gain_rounded (G.law i) n hv

private theorem above_integrable [IsFiniteMeasure μ] (hm : Integrable id μ) (n : ℕ) (v : ℝ) :
    Integrable (above n v) μ := by
  have ht : Integrable (fun x => pos (x-v)) μ :=
    (hm.sub (integrable_const v)).sup (integrable_const (0:ℝ))
  exact ht.indicator measurableSet_Ioi

private theorem marks_integrable (h : G.bounded B) (hj : j ∈ G.indices) (n : ℕ) (v : ℝ) :
    Integrable (above n v) (G.marks j) := by
  cases j with
  | zero =>
    have hν := Cut.positive h n
    have : IsFiniteMeasure (Cut.cut G n).ν := ⟨hν.1⟩
    have hm : Integrable id (Cut.cut G n).ν := by
      refine Integrable.of_bound measurable_id.aestronglyMeasurable B ?_
      filter_upwards [hν.2] with x hx
      simpa only [id_eq,norm_eq_abs,abs_of_pos hx.1] using hx.2
    exact (integrable_indicator_iff measurableSet_Ioi).mpr
      ((hm.sub (integrable_const v)).sup (integrable_const (0:ℝ)))
  | succ i =>
    have hi : i ∈ G.active := by simpa [Game.indices] using hj
    have ho := (h.2.2.1 i hi).1
    have := ho.1
    exact above_integrable ho.2.2 n v

theorem change_cut (h : G.bounded B) (hf : F.bounded B) {μ ν : Law}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hm : Integrable id μ) (hn : Integrable id ν)
    (hj : j ∈ G.indices) (hs : Shift G F j μ ν ε) (he : 0 ≤ ε) (n : ℕ) :
    Change (Cut.cut G n) (Cut.cut F n) j (charge (rounded μ n) (rounded ν n) ε) := by
  refine ⟨by simp [Cut.cut,hs.active],hs.running,fun i hi => ?_,fun hj => ?_,fun v hv => ?_⟩
  · simp only [Cut.cut,hs.labels i hi]
  · simp only [Cut.cut,hs.stream hj]
  · have hj' : j ∈ F.indices := by simpa only [Game.indices,hs.active] using hj
    have eq := congrArg (fun ρ : Law => ∫ x, above n v x ∂ρ) hs.marks
    rw [integral_add_measure (marks_integrable hf hj' n v)
          ((above_integrable hn n v).smul_measure ENNReal.ofReal_ne_top),
        integral_add_measure (marks_integrable h hj n v)
          ((above_integrable hm n v).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal he,
        smul_eq_mul,smul_eq_mul] at eq
    rw [gain_cut_marks F j n hv,gain_cut_marks G j n hv,charge,delta,
      gain_rounded μ n hv,gain_rounded ν n hv,eq_sub_iff_add_eq.mpr eq]
    ring

end Sharp.PS.Trial
