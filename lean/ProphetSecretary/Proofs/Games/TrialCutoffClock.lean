module

public import ProphetSecretary.Proofs.Games.TrialCutoffSave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integrating the contribution of a single label over its independent clock. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Cutoff
open Game

variable {E : Normal} {x y : ℝ} {i : ℕ}

private theorem triangle (hx : x ∈ Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..1, max (x-t) 0) = x^2/2 := by
  have hc : Continuous (fun t => max (x-t) 0) := by fun_prop
  have h₁ : (∫ t in (0:ℝ)..x, max (x-t) 0) = ∫ t in (0:ℝ)..x, x-t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx.1]
    exact fun _ ht => max_eq_left (sub_nonneg.mpr ht.2)
  have h₂ : (∫ t in x..1, max (x-t) 0) = ∫ _ in x..1, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx.2]
    exact fun _ ht => max_eq_right (sub_nonpos.mpr ht.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 x)
    (hc.intervalIntegrable x 1),h₁,h₂,intervalIntegral.integral_sub (g := fun t => t)
    intervalIntegrable_const (continuous_id.intervalIntegrable _ _),integral_id,
    intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
  ring

private theorem clipped_integral (hx : 0 ≤ x) (hy : y ∈ Icc x 1) :
    (∫ t, min x (max (y-(1-t)) 0) ∂uniform) = x*y-x^2/2 := by
  have hr := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun t => min x (max (y-t) 0)) 1
  rw [sub_self,sub_zero,intervalIntegral.integral_of_le zero_le_one] at hr
  have he (t : ℝ) : min x (max (y-t) 0) = max (y-t) 0 - max (y-x-t) 0 := by
    rcases le_total (y-t) x with h|h
    · rw [min_eq_right (max_le h hx),max_eq_right (show y-x-t ≤ 0 by linarith),sub_zero]
    rw [min_eq_left (h.trans (le_max_left _ _)),max_eq_left (hx.trans h),
      max_eq_left (show 0 ≤ y-x-t by linarith)]
    ring
  rw [uniform,hr]
  simp_rw [he]
  have hc (z : ℝ) : Continuous (fun t => max (z-t) 0) := by fun_prop
  rw [intervalIntegral.integral_sub ((hc y).intervalIntegrable _ _)
    ((hc (y-x)).intervalIntegrable _ _),triangle ⟨hx.trans hy.1,hy.2⟩,
    triangle ⟨sub_nonneg.mpr hy.1,(sub_le_self _ hx).trans hy.2⟩]
  ring

theorem clock_prob (hx : x ∈ Icc (0:ℝ) 1) :
    uniform.real (Ioi (1-x)) = x := by
  rw [uniform,measureReal_restrict_apply measurableSet_Ioi,inter_comm,Ioc_inter_Ioi,
    max_eq_right (sub_nonneg.mpr hx.2),Real.volume_real_Ioc,sub_sub_cancel,max_eq_left hx.1]

namespace Budget
variable (b : Budget E)

theorem part_meas (s : ℝ) (i : ℕ) : Measurable (b.part s i) :=
  Measurable.ite (measurableSet_lt measurable_const (by fun_prop :
    Measurable (fun w : Sample => (w.1 i).1))) measurable_const measurable_const

theorem part_int (h : E.valid) (hi : i ∈ b.F) :
    Integrable (b.part E.d i) E.G.sample := by
  have := sample_prob h.2.2.2.1
  refine Integrable.of_bound (b.part_meas _ _).aestronglyMeasurable (b.f i) ?_
  filter_upwards with w
  rw [norm_of_nonneg (b.part_bounds hi E.d w).1]
  exact (b.part_bounds hi E.d w).2

theorem load_int (h : E.valid) :
    Integrable (b.load E.d) E.G.sample := by
  have := sample_prob h.2.2.2.1
  exact (integrable_const _).add (integrable_finsetSum _ (fun _ hi => b.part_int h hi))

theorem gain_meas (i : ℕ) : Measurable (b.gain i) := by
  have hr : Measurable (b.rest i) := measurable_const.sub (measurable_const.add
    (Finset.measurable_fun_sum _ fun k _ => b.part_meas _ k))
  exact measurable_const.min ((hr.sub (measurable_const.sub (by fun_prop :
    Measurable (fun w : Sample => (w.1 i).1)))).max measurable_const)

theorem gain_int (h : E.valid) (hi : i ∈ b.F) : Integrable (b.gain i) E.G.sample := by
  refine (b.part_int h hi).mono' (b.gain_meas i).aestronglyMeasurable ?_
  filter_upwards with w
  rw [norm_of_nonneg (b.gain_bounds hi w).1]
  exact (b.gain_bounds hi w).2

theorem part_mean (h : E.valid) (hd : E.d ≤ 1) (hi : i ∈ b.F) :
    (∫ w, b.part E.d i w ∂E.G.sample) = E.d * b.f i := by
  have := (h.2.2.2.1.2.2.1 i (b.sub hi).1).1.1
  have mp := measurePreserving_fst.comp (label_marginal h.2.2.2.1 i (b.sub hi).1)
  have hm : Measurable ((Ioi (1-E.d)).indicator (fun _ => b.f i)) :=
    measurable_const.indicator measurableSet_Ioi
  exact (integral_pull mp hm).trans (by
    rw [integral_indicator measurableSet_Ioi,setIntegral_const,clock_prob ⟨(d_pos h).le,hd⟩,
      smul_eq_mul])

theorem load_mean (h : E.valid) (hd : E.d ≤ 1) :
    (∫ w, b.load E.d w ∂E.G.sample) = E.d * b.total := by
  have := sample_prob h.2.2.2.1
  unfold load total
  rw [integral_add (integrable_const _) (integrable_finsetSum _ (fun _ hi => b.part_int h hi)),
    integral_const,probReal_univ,one_smul,integral_finsetSum _ (fun _ hi => b.part_int h hi),
    mul_add,Finset.mul_sum]
  exact congrArg (_+·) (Finset.sum_congr rfl fun _ hi => b.part_mean h hd hi)

theorem rest_mean (h : E.valid) (hd : E.d ≤ 1) (hi : i ∈ b.F) :
    (∫ w, b.rest i w ∂E.G.sample) = E.d - E.d * b.total + E.d * b.f i := by
  have := sample_prob h.2.2.2.1
  rw [funext (b.rest_eq hi),integral_add (f := fun w => E.d - b.load E.d w)
    ((integrable_const _).sub (b.load_int h)) (b.part_int h hi),
    integral_sub (integrable_const _) (b.load_int h),b.part_mean h hd hi,b.load_mean h hd,
    integral_const,probReal_univ,one_smul]

theorem gain_mean (h : E.valid) (hd : E.d ≤ 1) (hi : i ∈ b.F) :
    (∫ w, b.gain i w ∂E.G.sample) =
      b.f i * (E.d - E.d * b.total + E.d * b.f i) - (b.f i)^2/2 := by
  have := sample_prob h.2.2.2.1
  have := (h.2.2.2.1.2.2.1 i (b.sub hi).1).1.1
  have mp := refresh_map h.2.2.2.1 i
  rw [show E.G.clocks i = uniform.prod (E.G.law i) by simp [clocks,(b.sub hi).1]] at mp
  have hi' := (mp.integrable_comp (b.gain_meas _).aestronglyMeasurable).mpr (b.gain_int h hi)
  have hr : Integrable (b.rest i) E.G.sample := by
    rw [funext (b.rest_eq hi)]
    exact ((integrable_const _).sub (b.load_int h)).add (b.part_int h hi)
  have he (w : Sample) (p : ℝ × ℝ) : b.rest i (refresh i p w) = b.rest i w := by
    unfold rest
    congr 2
    exact Finset.sum_congr rfl fun k hk => by simp [part,refresh,(Finset.mem_erase.mp hk).1]
  simp only [Function.comp_def] at hi'
  have he' (w : Sample) :
      (∫ p, b.gain i (refresh i p w) ∂uniform.prod (E.G.law i)) =
        b.f i * b.rest i w - (b.f i)^2/2 := by
    have hg : Measurable (fun t => min (b.f i) (max (b.rest i w - (1-t)) 0)) := by fun_prop
    rw [← clipped_integral (b.hf i hi) (b.rest_bounds h hd hi w),
      ← integral_pull (measurePreserving_fst (ν := E.G.law i)) hg]
    apply integral_congr_ae
    filter_upwards with p
    rw [gain,he]
    simp [refresh]
  rw [← integral_pull mp (b.gain_meas i),integral_prod_symm _ hi']
  simp_rw [he']
  rw [integral_sub (hr.const_mul _) (integrable_const _), integral_const_mul,
    b.rest_mean h hd hi,integral_const,probReal_univ,one_smul]

theorem save_int (h : E.valid) : Integrable b.save E.G.sample := by
  have := sample_prob h.2.2.2.1
  exact (((integrable_const E.d).sub (b.load_int h)).const_mul b.r).add
    (integrable_finsetSum _ (fun _ hi => b.gain_int h hi))

theorem save_mean (h : E.valid) (hd : E.d ≤ 1) :
    b.total * (E.d - max E.d (1/2) * b.total) ≤ ∫ w, b.save w ∂E.G.sample := by
  have := sample_prob h.2.2.2.1
  have hg (i : ℕ) (hi : i ∈ b.F) :
      b.f i * (E.d - max E.d (1/2) * b.total) ≤ ∫ w, b.gain i w ∂E.G.sample := by
    have hu : b.f i ≤ b.total := le_trans
      (Finset.single_le_sum b.hf hi) (le_add_of_nonneg_left b.hr)
    rw [b.gain_mean h hd hi]
    have h₁ := mul_le_mul_of_nonneg_left (le_max_left E.d (1/2))
      (mul_nonneg (b.hf i hi) (sub_nonneg.mpr hu))
    have h₂ := mul_le_mul_of_nonneg_left (le_max_right E.d (1/2)) (sq_nonneg (b.f i))
    linarith
  have hs : Integrable (fun w => b.r * (E.d - b.load E.d w)) E.G.sample :=
    ((integrable_const _).sub (b.load_int h)).const_mul _
  unfold save
  rw [integral_add hs (integrable_finsetSum _ fun _ hi => b.gain_int h hi),
    integral_const_mul,integral_sub (integrable_const _) (b.load_int h),
    integral_const,probReal_univ,one_smul,b.load_mean h hd,
    integral_finsetSum _ fun _ hi => b.gain_int h hi]
  conv_lhs => lhs; unfold total
  rw [add_mul,Finset.sum_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_right (le_max_left _ _) b.total_bounds.1) _) b.hr)
    (Finset.sum_le_sum hg)

end Budget
end Sharp.PS.Cutoff
