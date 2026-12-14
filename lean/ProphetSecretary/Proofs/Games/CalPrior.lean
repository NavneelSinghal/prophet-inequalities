module

public import Mathlib.MeasureTheory.Measure.Support
public import ProphetSecretary.Proofs.Games.CalExcess
public import ProphetSecretary.Proofs.Games.CalDerivative

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Cal
open Game
variable {G : Game} {B x : ℝ} {j : ℕ} {μ : Law}

theorem support_iff : supports μ x ↔ x ∈ μ.support := by
  rw [Measure.mem_support_iff_forall]
  refine ⟨fun h U hU => ?_,fun h ε hε => h _ (Ioo_mem_nhds
    (sub_lt_self _ hε) (lt_add_of_pos_right _ hε))⟩
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hU
  rw [Real.ball_eq_Ioo] at he
  exact (h _ hε).trans_le (measure_mono he)

theorem support_ae (μ : Law) : ∀ᵐ x ∂μ, supports μ x := by
  simp_rw [support_iff]
  exact Measure.support_mem_ae

theorem support_eq {g : ℝ → ℝ} {a : ℝ} (hg : Continuous g)
    (he : ∀ᵐ x ∂μ, g x = a) (hx : supports μ x) : g x = a :=
  Measure.support_subset_of_isClosed (isClosed_eq hg continuous_const) he (support_iff.mp hx)

theorem A_zero (h : G.bounded B) (hb : G.bonus = 0) (j : ℕ) :
    G.A j 0 = 0 ∧ G.R j 0 = 0 := by
  have hw (w : Sample) (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :=
    W_nonneg h hb j w (Ioc_subset_Icc_self ht)
  constructor
  · unfold A
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    refine Eq.trans (integral_congr_ae (g:=fun _ => (0:ℝ)) (.of_forall fun w => ?_)) (by simp)
    exact Eq.trans (integral_congr_ae (g:=fun _ => (0:ℝ))
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => by
        simp [pos,hw w t ht])) (by simp)
  · unfold R
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    refine Eq.trans (integral_congr_ae (g:=fun _ => (0:ℝ)) (.of_forall fun w => ?_)) (by simp)
    exact Eq.trans (integral_congr_ae (g:=fun _ => (0:ℝ))
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => by
        simp [ind,(hw w t ht).not_gt])) (by simp)

end Sharp.PS.Cal
