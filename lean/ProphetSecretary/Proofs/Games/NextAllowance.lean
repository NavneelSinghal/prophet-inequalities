module

public import ProphetSecretary.Proofs.Games.NextReward
public import ProphetSecretary.Proofs.Games.CutTime

/-! Measurability and convergence for the finite stopping recursion.
The allowance bounds the contribution of paths on which the recursion
stops before reaching the end of the offers. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Next
open Game

variable {G : Game} {B : ℝ}

theorem obs_reward {r : Policy} (hr : G.Legal r) (u : ℝ) : Obs G (reward G r u) := by
  have hm : Measurable (fun w : Draw => (u, encode w)) :=
    measurable_const.prodMk measurable_encode
  have hp := (G.measurable_score.comp (hr.1.comp hm)).ennreal_ofReal
  simpa only [Obs,reward,Function.comp_def,Game.play,events_encode] using hp

theorem obs_allowance (G : Game) (K : ℝ) (n : ℕ) : Obs G (allowance K n) :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_card G))
    measurable_const measurable_const

theorem upper_obs (h : G.bounded B) (hb : G.bonus = 0) (hJ : 0 < G.J)
    (K : ℝ) (n : ℕ) : Obs G (upper G K n) :=
  Measurable.add (obs_reward (Cut.legal_opt h hb hJ) 0) (obs_allowance G K n)

/-- On each draw the allowance vanishes once n reaches the number of
distinct offers. Its constant upper bound has finite integral. -/
theorem allowance_limit (h : G.bounded B) (ha : G.active.Finite) (hν : G.ν univ < ⊤)
    (K : ℝ) : Tendsto (fun n => mean G (allowance K n)) atTop (𝓝 0) := by
  have := law_prob h hν
  have lim (w : Draw) : Tendsto (fun n => allowance K n (offers G w)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (offers_finite ha w).toFinset.card] with n hn
    rw [← Set.ncard_eq_toFinset_card _ (offers_finite ha w)] at hn
    exact (ite_eq_right (not_lt.mpr hn)).symm
  have bound (n : ℕ) : (fun w => allowance K n (offers G w)) ≤ᵐ[Next.law G]
      (fun _ => ENNReal.ofReal K) := by
    filter_upwards with w
    unfold allowance
    split <;> simp
  have hlim := tendsto_lintegral_of_dominated_convergence
    (F := fun n w => allowance K n (offers G w)) (f := fun _ => 0)
    (fun _ => ENNReal.ofReal K) (obs_allowance G K) bound
    (by simp) (Eventually.of_forall lim)
  simpa only [mean,lintegral_zero] using hlim

theorem upper_limit (h : G.bounded B) (hb : G.bonus = 0) (hJ : 0 < G.J)
    (ha : G.active.Finite) (hν : G.ν univ < ⊤) (K : ℝ) :
    Tendsto (fun n => mean G (upper G K n)) atTop (𝓝 (mean G (reward G G.optimal 0))) := by
  have eq (n : ℕ) : mean G (upper G K n) =
      mean G (reward G G.optimal 0) + mean G (allowance K n) :=
    lintegral_add_left (obs_reward (Cut.legal_opt h hb hJ) 0) _
  simpa only [eq,add_zero] using
    (allowance_limit h ha hν K).const_add (mean G (reward G G.optimal 0))

end Sharp.PS.Next
