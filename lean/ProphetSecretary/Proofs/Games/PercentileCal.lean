module

public import ProphetSecretary.Proofs.Games.PercentileCalBounds
public import ProphetSecretary.Proofs.Games.PercentileCouple
public import ProphetSecretary.Proofs.Games.PercentileTriangle

import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Sharp.Cloud Topology
namespace Sharp.PS.Percentile
open Game
variable {G : Game} {E : Normal} {i j : ℕ} {B x y s t : ℝ}

/-- The calibration estimate for the mean time of an erased trial,
from the last section of lift.tex. -/
theorem calibration_time (h : E.valid) (hi : i ∈ E.G.active) (hj : j ∈ E.G.indices)
    (hji : j ≠ i+1) (hx : x ∈ Ioo 0 y) (hs : supports (E.G.marks j) x)
    (hc : 0 < c) (hc1 : c < 1) :
    (1-c) * E.G.meanTime i j x ≤ 3*c*(E.G.law i).real (Iio y)/2 := by
  have hb := h.2.2.2.1
  have ho := h.1.1.2.1
  have := sample_prob hb
  have hu : E.G.finiteUnit := ⟨h.1.1,h.2.1,h.2.2.1⟩
  have hl := rank_lower hu hi j x
  rw [h.2.2.2.2.2.1.2.2.2.2.2.1] at hl
  have ht := triangle (joint_int hb ho i j x) (eligibility_int hb ho i j x)
    (fun _ _ => integral_nonneg fun _ => le_max_right _ _)
    (fun _ _ => ⟨measureReal_nonneg,measureReal_le_one⟩)
    (coupling hu i j x)
  change 2 * E.G.meanTime i j x ≤ _ at ht
  linarith only [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hc1.le),
    hl.trans (rank_upper h hi hj hji hx hs hc)]

end Sharp.PS.Percentile
