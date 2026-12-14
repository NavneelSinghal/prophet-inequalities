module

public import ProphetSecretary.Proofs.IID.Prophet
public import ProphetSecretary.Proofs.Games.NextSplit

/-! Single-batch experiments with a possible deterministic offer. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.IID.Ranked
open Game

def μ (I : Ranked) (s : ℝ) : Law := ENNReal.ofReal s • I.ν
def phase (I : Ranked) (q : Bool) (s : ℝ) := I.game.subset (if q then {0} else ∅) s
def scene (I : Ranked) (q : Bool) (t : ℝ) (b : Batch) :=
  if q then insert (t,1,I.d) (Game.pointsOf b) else Game.pointsOf b
def stop (r : Policy) (u : ℝ) (E : Set Event) := first (eligible r u E)
def gain (C : ℝ → ℝ) (e : Event) :=
  if source e = 0 ∧ e ≠ expiry then pos (amount e - C e.1) else 0

scoped instance finite_μ (I : Ranked) (s : ℝ) : IsFiniteMeasure (I.μ s) :=
  ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top I.ν _)⟩

theorem int_ν (I : Ranked) : Integrable id I.ν :=
  (integrable_map_measure measurable_id.aestronglyMeasurable I.measurable.aemeasurable).mpr I.finite

theorem int_μ (I : Ranked) (s : ℝ) : Integrable id (I.μ s) :=
  I.int_ν.smul_measure ENNReal.ofReal_ne_top

theorem nn_ν (I : Ranked) : ∀ᵐ y ∂I.ν, 0 ≤ y := by
  rw [ν,ae_map_iff I.measurable.aemeasurable measurableSet_Ici]
  exact I.higher.mono fun _ hy => I.hd.trans hy.le

theorem nn_μ (I : Ranked) (s : ℝ) : ∀ᵐ y ∂I.μ s, 0 ≤ y :=
  Measure.ae_smul_measure I.nn_ν _

end Sharp.IID.Ranked
