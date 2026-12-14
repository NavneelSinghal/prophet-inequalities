module

public import ProphetSecretary.Proofs.FO.DistinguishedReciprocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The prefix bound in free-order.tex lines 1022–1035. Differentiate
x C(1/x) away from zero and use the winner probability bound at zero. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology

namespace Sharp.FO.Big
open Arrival

variable {n : ℕ} {X : Family n} {a : Fin n → ℝ}

theorem curve_mem (hX : Regular X) (ha : Speeds a) {r : ℝ} (hr : 0 ≤ r) :
    curve X a r ∈ Icc 0 1 := by
  have hb (i : Fin n) := mul_nonneg (ha.1 i).le hr
  refine ⟨Finset.sum_nonneg fun i _ => intervalIntegral.integral_nonneg (hb i)
    (fun p _ => (pi_mem hX i p).1), ?_⟩
  exact (border hX (fun i => a i*r) hb).trans
    (sub_le_self _ (Finset.prod_nonneg fun _ _ => le_max_right _ _))

theorem C_deriv (hX : Regular X) (i : Fin n) (b : ℝ) :
    HasDerivAt (Cᵢ X i) (πwin X i b) b := by
  have hc := pi_cont hX i
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable ..)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem prefix_deriv (hX : Regular X) (a : Fin n → ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => y * curve X a (1/y)) (profile X a x) x := by
  rw [profile_at hx]
  simp only [curve, T, Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  have hd : HasDerivAt (fun y => 1/y) ((0*x - 1*1)/x^2) x :=
    (hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) hx.ne'
  have hc := (C_deriv hX i (a i*(1/x))).comp x (hd.const_mul (a i))
  refine ((hasDerivAt_id' x).fun_mul hc).congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp
  ring

theorem prefix_cont (hX : Regular X) (ha : Speeds a) {s : ℝ} :
    ContinuousOn (fun y => y * curve X a (1/y)) (Icc 0 s) := by
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hx
  · rw [ContinuousWithinAt]
    simp only [zero_mul]
    apply squeeze_zero' _ _ (show Tendsto id (𝓝[Icc 0 s] (0:ℝ)) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact mul_nonneg hy.1 (curve_mem hX ha (one_div_nonneg.mpr hy.1)).1
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact mul_le_of_le_one_right hy.1 (curve_mem hX ha (one_div_nonneg.mpr hy.1)).2
  · exact (prefix_deriv hX a hx).continuousAt.continuousWithinAt

theorem profile_prefix (hX : Regular X) (ha : Speeds a) {s : ℝ} (hs : 0 < s) :
    (∫ x in (0:ℝ)..s, profile X a x) = s * curve X a (1/s) := by
  have hi : AntitoneOn (profile X a) (uIcc 0 s) := by
    rw [uIcc_of_le hs.le]
    exact (profile_anti hX ha).mono Icc_subset_Ici_self
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.le (prefix_cont hX ha)
    (fun x hx => prefix_deriv hX a hx.1) hi.intervalIntegrable, zero_mul, sub_zero]

theorem profile_prefix_le (hX : Regular X) (ha : Speeds a) {s : ℝ} (hs : 0 < s) :
    (∫ x in (0:ℝ)..s, profile X a x) ≤ s * (1 - ∏ i, max (1 - a i/s) 0) := by
  rw [profile_prefix hX ha hs]
  apply mul_le_mul_of_nonneg_left _ hs.le
  simpa only [curve,mul_one_div] using border hX (fun i => a i*(1/s))
    (fun i => mul_nonneg (ha.1 i).le (one_div_nonneg.mpr hs.le))

end Sharp.FO.Big
