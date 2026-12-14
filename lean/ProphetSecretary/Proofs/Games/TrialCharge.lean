module

public import ProphetSecretary.Proofs.Games.TrialShift
public import ProphetSecretary.Proofs.Games.TrialFee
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


/- On a nonnegative continuation price the trial gain is bounded by the
absolute amount. Truncation does not increase this bound. Negative marks
contribute zero at every nonnegative price, even before truncation. -/

variable {μ ν : Law}

private theorem abs_rnd (n : ℕ) (y : ℝ) : |Cut.rnd n y| ≤ |y| := by
  unfold Cut.rnd
  split <;> simp

private theorem abs_pos {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : |pos (y-x)| ≤ |y| := by
  rw [abs_of_nonneg (show 0 ≤ pos (y-x) from le_max_right _ _)]
  exact max_le ((sub_le_self y hx).trans (le_abs_self _)) (abs_nonneg _)

theorem rounded_int (hm : Integrable id μ) (n : ℕ) : Integrable id (rounded μ n) := by
  rw [rounded,integrable_map_measure measurable_id.aestronglyMeasurable
    (Cut.rnd_meas n).aemeasurable]
  exact hm.mono (Cut.rnd_meas n).aestronglyMeasurable
    (.of_forall fun y => by simpa [Real.norm_eq_abs] using abs_rnd n y)

private theorem abs_gain (hm : Integrable id μ) {x : ℝ} (hx : 0 ≤ x) :
    |gain μ x| ≤ ∫ y, |y| ∂μ := by
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) hm.abs ?_)
  exact .of_forall (abs_pos hx)

theorem rounded_budget (hm : Integrable id μ) (hn : Integrable id ν) (n : ℕ) :
    budget (rounded μ n) (rounded ν n) ≤ budget μ ν := by
  have he {ρ : Law} (hi : Integrable id ρ) :
      (∫ y, |y| ∂rounded ρ n) ≤ ∫ y, |y| ∂ρ := by
    rw [rounded,integral_map (Cut.rnd_meas n).aemeasurable
      (show AEStronglyMeasurable (fun y : ℝ => |y|) _ from continuous_abs.aestronglyMeasurable)]
    exact integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) hi.abs
      (.of_forall (abs_rnd n))
  exact add_le_add (he hm) (he hn)

theorem charge_cont [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hm : Integrable id μ) (hn : Integrable id ν) (ε : ℝ) :
    Continuous (charge μ ν ε) :=
  continuous_const.mul ((gain_cont μ hm).sub (gain_cont ν hn))

theorem charge_bound (hm : Integrable id μ) (hn : Integrable id ν) {ε : ℝ} (he : 0 ≤ ε) :
    ∀ x ≥ 0, |charge μ ν ε x| ≤ ε * budget μ ν := by
  intro x hx
  rw [charge,abs_mul,abs_of_nonneg he]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (abs_gain hm hx) (abs_gain hn hx))) he

theorem rounded_cont [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hm : Integrable id μ) (hn : Integrable id ν) (ε : ℝ) (n : ℕ) :
    Continuous (charge (rounded μ n) (rounded ν n) ε) := by
  have : IsFiniteMeasure (rounded μ n) := by unfold rounded; infer_instance
  have : IsFiniteMeasure (rounded ν n) := by unfold rounded; infer_instance
  exact charge_cont (rounded_int hm n) (rounded_int hn n) ε

theorem rounded_bound (hm : Integrable id μ) (hn : Integrable id ν) {ε : ℝ}
    (he : 0 ≤ ε) (n : ℕ) :
    ∀ x ≥ 0, |charge (rounded μ n) (rounded ν n) ε x| ≤ ε * budget μ ν := by
  exact fun x hx => (charge_bound (rounded_int hm n) (rounded_int hn n) he x hx).trans
    (mul_le_mul_of_nonneg_left (rounded_budget hm hn n) he)

private theorem gain_limit (hm : Integrable id μ) {x : ℝ} (hx : 0 ≤ x)
    {x' : ℕ → ℝ} (h0 : ∀ n, 0 ≤ x' n) (ht : Tendsto x' atTop (𝓝 x)) :
    Tendsto (fun n => gain (rounded μ n) (x' n)) atTop (𝓝 (gain μ x)) := by
  have he (n : ℕ) : gain (rounded μ n) (x' n) = ∫ y, pos (Cut.rnd n y-x' n) ∂μ :=
    integral_map (Cut.rnd_meas n).aemeasurable
      (((measurable_id.sub measurable_const).max measurable_const).aestronglyMeasurable)
  simp_rw [he]
  refine tendsto_integral_of_dominated_convergence (fun y => |y|) ?_ hm.abs ?_ ?_
  · intro n
    exact (((Cut.rnd_meas n).sub measurable_const).max measurable_const).aestronglyMeasurable
  · intro n
    filter_upwards with y
    rw [Real.norm_eq_abs]
    exact (abs_pos (h0 n) _).trans (abs_rnd n y)
  · filter_upwards with y
    by_cases hy : 0 < y
    · have hlim : Tendsto (fun n => Cut.rnd n y) atTop (𝓝 y) := by
        apply tendsto_const_nhds.congr'
        filter_upwards [Cut.cutoff_tendsto.eventually (eventually_lt_nhds hy)] with n hn
        exact (ite_eq_left hn).symm
      exact (hlim.sub ht).max tendsto_const_nhds
    · have hy' := le_of_not_gt hy
      have hh (n : ℕ) : pos (Cut.rnd n y-x' n) = 0 := by
        rw [Cut.rnd,ite_eq_right (hy'.trans (Cut.cutoff_pos n).le).not_gt]
        exact max_eq_right (sub_nonpos.mpr (h0 n))
      simp only [hh,show pos (y-x) = 0 from max_eq_right (sub_nonpos.mpr (hy'.trans hx))]
      exact tendsto_const_nhds

theorem rounded_limit (hm : Integrable id μ) (hn : Integrable id ν) (ε : ℝ) :
    ∀ x ≥ 0, ∀ x' : ℕ → ℝ, (∀ n, 0 ≤ x' n) → Tendsto x' atTop (𝓝 x) →
      Tendsto (fun n => charge (rounded μ n) (rounded ν n) ε (x' n))
        atTop (𝓝 (charge μ ν ε x)) := by
  intro x hx x' h0 ht
  exact ((gain_limit hm hx h0 ht).sub (gain_limit hn hx h0 ht)).const_mul ε

end Sharp.PS.Trial
