module

public import ProphetSecretary.Proofs.Games.CompactData

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Compact
open Game
variable {G : Game} {B x b u : ℝ} {F : Game} {j : ℕ} {μ : Law}

theorem tail_sum (h : G.bounded B) (hx : 0 < x) :
    HasSum (tail G x) (G.count x - G.ν.real (Ioi x)) := by
  have ht := h.2.2.2.2.2 x hx
  rw [intensity,add_apply,Measure.sum_apply _ measurableSet_Ioi] at ht
  have hν := (ENNReal.add_lt_top.mp ht).1.ne
  have hs := (ENNReal.add_lt_top.mp ht).2.ne
  rw [count,measureReal_def,intensity,add_apply,Measure.sum_apply _ measurableSet_Ioi,
    ENNReal.toReal_add hν hs,measureReal_def,add_sub_cancel_left]
  rw [ENNReal.tsum_toReal_eq (fun _ => ne_top_of_tsum_ne_top hs _)]
  convert ENNReal.hasSum_toReal hs using 1
  funext i
  by_cases hi : i ∈ G.active
  · simp [tail,hi,Measure.restrict_apply measurableSet_Ioi,inter_eq_left.mpr
      (Ioi_subset_Ioi hx.le),measureReal_def]
  · simp [tail,hi]

theorem tail_mem (h : G.bounded B) (x : ℝ) (i : ℕ) : tail G x i ∈ Icc (0:ℝ) 1 := by
  by_cases hi : i ∈ G.active
  · have := (h.2.2.1 i hi).1.1
    rw [tail,ite_eq_left hi]
    exact ⟨measureReal_nonneg,(measureReal_mono (subset_univ _)).trans (by simp)⟩
  · simp [tail,hi]

end Sharp.PS.Compact
