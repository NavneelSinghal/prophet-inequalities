module

public import ProphetSecretary.Proofs.Games.TrialContactLaw
public import ProphetSecretary.Proofs.Games.Rate
public import ProphetSecretary.Proofs.Games.FirstReachLaw
import all ProphetSecretary.Proofs.Games.SmallMean
import Mathlib.Tactic.Ring

/-! A continuation is worth at most the running reward plus the
maximum possible mark times the probability of a positive offer. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Mass
open Game

variable {E : Normal} {G : Game} {V s : ℝ} {j : ℕ}

theorem value_le (hb : G.bounded V) (h0 : G.bonus = 0) :
    G.V ≤ G.J + V * (1 - prob G.sample (fun w => G.M w ≤ 0)) := by
  have := sample_prob hb
  have hm : MeasurableSet {w | G.M w ≤ 0} := measurableSet_le G.measurable_M measurable_const
  refine (Small.prophet_upper hb h0).trans (add_le_add le_rfl ?_)
  let f := {w | G.M w ≤ 0}.indicator (fun _ => V)
  have he : (∫ w, V - f w ∂G.sample) = V * (1 - prob G.sample (fun w => G.M w ≤ 0)) := by
    unfold f
    rw [integral_sub (integrable_const _) ((integrable_const _).indicator hm),
      integral_indicator_const _ hm,integral_const,probReal_univ,one_smul,smul_eq_mul,prob]
    ring
  rw [← he]
  refine integral_mono_ae (integrable_M hb)
    ((integrable_const _).sub ((integrable_const _).indicator hm)) ?_
  filter_upwards [M_le hb] with w hw
  change G.M w ≤ V - f w
  by_cases hh : G.M w ≤ 0
  · simp [f,hh]
  · simpa [f,hh] using hw

theorem qExcept_eq (h : E.valid) (j : ℕ) :
    let F := E.ordinary.without j
    E.qExcept j = prob F.sample (fun w => F.M w ≤ 0) := by
  let F := E.ordinary.without j
  have hb : E.ordinary.bounded E.G.V := bounded_without h.2.2.2.1 1
  have mp : MeasurePreserving (Pending.project F.active) E.ordinary.sample F.sample :=
    Pending.project_map hb (fun _ hi => hi.1)
  have he (w : Sample) : F.events (Pending.project F.active w) = F.events w := by
    unfold events
    congr 1
    exact image_congr fun i hi => by simp [Pending.project,Pending.mark,hi]
  have hm : MeasurableSet {w | F.M w ≤ 0} := measurableSet_le F.measurable_M measurable_const
  refine Eq.trans ?_ (mp.measureReal_preimage hm.nullMeasurableSet)
  apply measureReal_congr
  refine .of_forall fun w => ?_
  change E.ordinary.rivals j w = 0 ↔ F.M (Pending.project F.active w) ≤ 0
  rw [Contact.rivals_eq,M,M,he]
  exact ⟨le_of_eq,fun hh => le_antisymm hh (F.M_nonneg w)⟩

end Sharp.PS.Mass
