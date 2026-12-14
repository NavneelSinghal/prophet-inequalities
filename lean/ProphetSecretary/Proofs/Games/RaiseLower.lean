module

public import ProphetSecretary.Proofs.Games.RaiseLowerTime
public import ProphetSecretary.Proofs.Games.RaiseSum

/-! Sum the lower bound over erased sources in lift.tex:291. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Raise
open Game

theorem lower {G : Game} {i : ℕ} {y : ℝ} (h : Setup G i y)
    (hr : (old G i y).restores (G.raised i y) (G.erased i y)) :
    G.trialSum (G.erased i y) (fun j x => (1-G.meanTime i j x)*G.integratedGain i j x) ≤
      (G.raised i y).Tadd (G.erased i y) := by
  let f (j : G.indices) := ∫ x, (1-G.meanTime i j x)*G.integratedGain i j x ∂G.erased i y j
  let g (j : G.indices) := ∫ x, unguarded (G.raised i y) j x ∂G.erased i y j
  have hn (j : G.indices) : 0 ≤ f j :=
    integral_nonneg fun x => (after_clock h hr.2.1.1 j x).1
  have hl (j : G.indices) : f j ≤ g j :=
    integral_mono_of_nonneg (.of_forall fun x => (after_clock h hr.2.1.1 j x).1)
      (Tadd_int h hr j.property) (.of_forall fun x => (after_clock h hr.2.1.1 j x).2)
  have hg : Summable g := Tadd_sum h hr
  exact (Summable.of_nonneg_of_le hn hl hg).tsum_le_tsum hl hg

end Sharp.PS.Raise
