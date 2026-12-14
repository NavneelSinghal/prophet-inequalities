module

public import ProphetSecretary.Proofs.Games.SmallData
public import ProphetSecretary.Proofs.Games.Pending
import Mathlib.Tactic.Linarith

/-! Withholding a label of sufficiently large index. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Floor
open Game
variable {G : Game}

/-- On a path which stops before expiry, fix one eligible offer.
For all large indices it remains eligible after withholding that label.
The price changes by at most the uniform error of cutting the game
before the withheld index. -/
private theorem eventually_same (h : G.Extremal) (w : Sample) :
    ∀ᶠ j in atTop, G.H j 1 w ↔ G.H 0 1 w := by
  obtain ⟨B,hb⟩ := h.1.1
  let S (e : Event) (j : ℕ) :=
    {i ∈ G.active | i+1 ≠ source e ∧ (i+1 = j ∨ e.1 ≤ (w.1 i).1)}
  have hs (e : Event) : remaining e ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have hh (j : ℕ) : G.H j 1 w ↔ ∀ e ∈ G.events w, (j = 0 ∨ source e ≠ j) →
      G.v (S e j) (remaining e) < amount e → 1 ≤ e.1 := by
    constructor
    · intro hr e he hj hp
      refine hr e ⟨⟨he,hj⟩,?_⟩
      unfold optimal
      rwa [withheld_price]
    · rintro hr e ⟨⟨he,hj⟩,hp⟩
      unfold optimal at hp
      rw [withheld_price] at hp
      exact hr e he hj hp
  by_cases hw : G.H 0 1 w
  · refine .of_forall fun j => iff_of_true ((hh j).mpr ?_) hw
    intro e he _ hp
    refine (hh 0).mp hw e he (.inl rfl) (lt_of_le_of_lt (v_mono hb (hs e) ?_) hp)
    rintro i ⟨hi,hj,ht⟩
    exact ⟨hi,hj,.inr (ht.resolve_left (Nat.succ_ne_zero i))⟩
  have hn := mt (hh 0).mpr hw
  push Not at hn
  obtain ⟨e,he,_,hp,ht⟩ := hn
  obtain ⟨m,hm⟩ := ((Cut.error_limit hb).eventually_lt_const (sub_pos.mpr hp)).exists
  filter_upwards [eventually_gt_atTop m,eventually_gt_atTop (source e)] with j hj hje
  refine iff_of_false (fun h' => ht.not_ge ((hh j).mp h' e he (.inr hje.ne) ?_)) hw
  have heq : (Cut.cut G m).active ∩ S e j = (Cut.cut G m).active ∩ S e 0 := by
    ext i
    by_cases hi : i < m
    · have hne : i+1 ≠ j := ((Nat.succ_le_of_lt hi).trans_lt hj).ne
      simp [S,hne]
    · simp [Cut.cut,hi]
  have hu := (Cut.v_estimate hb h.1.2.1 (S e j) (hs e) m).2
  have hl := (Cut.v_estimate hb h.1.2.1 (S e 0) (hs e) m).1
  have hv : (Cut.cut G m).v (S e j) (remaining e) = (Cut.cut G m).v (S e 0) (remaining e) := by
    simp only [v,Game.subset,heq]
  rw [hv] at hu
  linarith only [hu,hl,hm]

theorem alpha_limit (h : G.Extremal) : Tendsto G.α atTop (𝓝 (G.α 0)) := by
  obtain ⟨B,hb⟩ := h.1.1
  have := sample_prob hb
  let A (j : ℕ) := {w | G.H j 1 w}
  have ha (j : ℕ) : MeasurableSet (A j) := measurableSet_setOfPred.mpr
    ((measurable_H hb h.1.2.1 j).comp (measurable_id.prodMk measurable_const))
  let f (j : ℕ) := (A j).indicator (1 : Sample → ℝ)
  have he : G.α = fun j => ∫ w, f j w ∂G.sample :=
    funext fun j => (integral_indicator_one (ha j)).symm
  rw [he]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun j => (measurable_const.indicator (ha j)).aestronglyMeasurable) (integrable_const _)
    (fun j => .of_forall fun w => ?_) (.of_forall fun w => ?_)
  · simp only [f,indicator,Pi.one_apply]
    split <;> simp
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_same h w] with j hj
    simp only [f,A,indicator,mem_ofPred_eq,hj]

theorem spare_infinite (h : G.Extremal) (_hm : Small.Means G) (ha : G.active.Infinite)
    {ε : ℝ} (he : 0 < ε) : ∃ i ∈ G.active, G.α (i+1) ≤ G.α 0 + ε := by
  obtain ⟨m,hm'⟩ := eventually_atTop.mp
    ((alpha_limit h).eventually_lt_const (lt_add_of_pos_right (G.α 0) he))
  obtain ⟨i,hi,hmi⟩ := ha.exists_gt m
  exact ⟨i,hi,(hm' _ (hmi.le.trans (Nat.le_succ i))).le⟩

end Sharp.PS.Floor
