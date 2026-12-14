module

public import ProphetSecretary.Proofs.Games.PercentileWaitLimit
public import ProphetSecretary.Proofs.Games.PercentileWaitBound
public import ProphetSecretary.Proofs.Games.PercentileCalClock
public import ProphetSecretary.Proofs.Games.PercentileCovariance

/-! Compare the mean time weighted by trial gain with the mean time
weighted by the positive part of x-s. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Percentile
open Game

theorem wait_time {E : Normal} {i j : ℕ} {x y : ℝ} (h : E.valid) (hi : i ∈ E.G.active)
    (_hj : j ∈ E.G.indices) (_hji : j ≠ i+1) (hx : x ∈ Ioo 0 y)
    (hc : 0 < c) (hu : c < 0.723) :
    E.G.meanTime i j x ≤ 1/2 - (1-(E.G.law i).real (Iio y))/19.332 := by
  refine le_trans ?_ (wait_ratio h hi hx hc hu)
  have hg : 0 ≤ E.G.integratedGain i j x :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ =>
      integral_nonneg fun _ => le_max_right _ _
  have hf := area_pos hx.1
  unfold meanTime
  rcases hg.eq_or_lt with hz|hp
  · rw [← hz,div_zero]
    exact div_nonneg (intervalIntegral.integral_nonneg zero_le_one fun _ hs =>
      mul_nonneg hs.1 (le_max_right _ _)) hf.le
  · have hh : E.G.finiteUnit := ⟨h.1.1,h.2.1,h.2.2.1⟩
    have hc' : Continuous (fun s => pos (x-s)) :=
      (continuous_const.sub continuous_id).max continuous_const
    exact (div_le_div_iff₀ hp hf).mpr (covariance (hc'.intervalIntegrable _ _)
      (joint_int h.2.2.2.1 h.1.1.2.1 i j x) (wait_ratio_mono hh i j x))

end Sharp.PS.Percentile
