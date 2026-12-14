module

public import ProphetSecretary.Proofs.Games.MomentCharge
public import ProphetSecretary.Proofs.Games.TrialDerivative
import all ProphetSecretary.Proofs.Games.TrialPayLimit

/-! Pass from the continuous approximation of the acceptance payoff to
the payoff for strict acceptance. The ramp vanishes at equality, so no
assumption about atoms in the mark distribution is needed. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Moment
open Charge

private theorem ramp_limit {μ : Law} [IsFiniteMeasure μ] {h : ℝ} (hh : 0 ≤ h)
    (hu : ∀ᵐ x ∂μ, 0 ≤ x) (v : ℝ) :
    Tendsto (fun n => ramp μ h n v) atTop (𝓝 (taken μ h v)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => h^2)
    (fun n => (show Continuous (Charge.reward h n v) by unfold Charge.reward saved pos; fun_prop).aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro n
    filter_upwards [hu] with x hx
    change ‖Charge.reward h n v x‖ ≤ h^2
    rw [Real.norm_of_nonneg (reward_mem hh n v hx).1]
    exact (reward_mem hh n v hx).2
  · filter_upwards with x
    by_cases hx : v < x
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (1/(x-v)))] with n hn
      have he := (div_le_iff₀ (sub_pos.mpr hx)).mp hn
      simp only [pos,max_eq_left (sub_pos.mpr hx).le,
        min_eq_left he,one_mul,ite_eq_left hx]
    · simp [pos,max_eq_right (sub_nonpos.mpr (not_lt.mp hx)),hx]

theorem part_charge_limit {G : Game} {B h : ℝ} (hg : Flow.regular G B)
    (hh : 0 ≤ h) {j : ℕ} (hj : j ∈ G.indices) :
    Tendsto (fun n => part G j (charge G h n j)) atTop (𝓝 (target G h j)) := by
  obtain ⟨hf,hn⟩ := marks_facts hg hj
  have ht : Tendsto (fun n => part G j (ramp (G.marks j) h n)) atTop
      (𝓝 (part G j (taken (G.marks j) h))) := by
    exact Trial.pay_tendsto (A:=fun _ => G) (D:=fun _ => G) (E:=fun _ => G)
      (W:=fun _ => id) (U:=fun _ => B) (V:=fun _ => B) (gn:=ramp (G.marks j) h)
      hg.1 j (fun _ => MeasurePreserving.id _) (fun _ => hg.1) (fun _ => hg.2.1)
      (fun _ => hg.1) (fun _ => hg.2.1) (fun n => ramp_cont hg hh n hj)
      (fun n v _ => ramp_bound hh n v hn)
      (.of_forall fun _ _ _ => .of_forall fun _ => Iff.rfl)
      (fun _ _ _ => ramp_limit hh hn _)
  refine (ht.const_add (part G j (jumps G h j))).congr fun n => ?_
  have he := Trial.pay_sub hg.1 hg.1 hg.2.1 hg.1 hg.2.1 j
    (charge_cont hg hh n hj) (ramp_cont hg hh n hj)
    (charge_bound hg hh n hj) (fun v _ => ramp_bound hh n v hn)
  simp only [charge,add_sub_cancel_right] at he
  exact eq_sub_iff_add_eq.mp he

end Sharp.PS.Moment
