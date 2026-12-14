module

public import ProphetSecretary.Proofs.Fixed.LossBend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical
namespace Sharp.Fixed.Loss


/-! Averaging the two triangles of the clock square. -/

attribute [local instance] uniform_prob
variable {F : Reduction} {i : ℕ} {x y s z : ℝ}

theorem flip_mean (f : Fn) :
    (∫ t, f (1-t) ∂uniform) = ∫ s, f s ∂uniform := by
  have hh := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) f 1
  rwa [sub_self,sub_zero,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one] at hh

theorem flip_int {f : Fn} (hf : Integrable f uniform) :
    Integrable (fun t => f (1-t)) uniform := by
  have hh := ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hf).comp_sub_left 1
  rw [sub_self,sub_zero] at hh
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hh.symm

theorem chance (hs : s ∈ unit) : (∫ z, ind (z < s) ∂uniform) = s := by
  have : NullSingletonClass uniform := by unfold uniform; infer_instance
  rw [int_ind _ (p := fun z => z < s) measurableSet_Iio]
  change uniform.real (Iio s) = _
  rw [measureReal_congr Iio_ae_eq_Iic, uniform,measureReal_restrict_apply measurableSet_Iic,
    inter_comm,Ioc_inter_Iic,inf_eq_right.mpr hs.2,volume_real_Ioc,sub_zero,max_eq_left hs.1]

def upper (f : Fn) (a : Pair) := ind (a.1 < 1-a.2) * f (1-a.2)
def lower (f : Fn) (a : Pair) := ind (1-a.2 < a.1) * f a.1

theorem upper_int {f : Fn} (hf : Integrable f uniform) : Integrable (upper f) timeLaw :=
  ((flip_int hf).comp_snd uniform).bdd_mul
    (ind_meas (measurableSet_lt measurable_fst (measurable_const.sub measurable_snd))).aestronglyMeasurable
    (Eventually.of_forall fun _ => ind_norm _)

theorem lower_int {f : Fn} (hf : Integrable f uniform) : Integrable (lower f) timeLaw :=
  (hf.comp_fst uniform).bdd_mul
    (ind_meas (measurableSet_lt (measurable_const.sub measurable_snd) measurable_fst)).aestronglyMeasurable
    (Eventually.of_forall fun _ => ind_norm _)

theorem upper_mean {f : Fn} (hf : Integrable f uniform) :
    (∫ a, upper f a ∂timeLaw) = ∫ s, s*f s ∂uniform := by
  rw [integral_prod_symm _ (upper_int hf),← flip_mean (fun s => s*f s)]
  apply integral_congr_ae
  filter_upwards [uniform_mem] with t ht
  simp only [upper,integral_mul_const,chance (one_sub_mem ht)]

theorem lower_mean {f : Fn} (hf : Integrable f uniform) :
    (∫ a, lower f a ∂timeLaw) = ∫ z, z*f z ∂uniform := by
  rw [integral_prod _ (lower_int hf)]
  apply integral_congr_ae
  filter_upwards [uniform_mem] with z hz
  simp only [lower,integral_mul_const]
  rw [flip_mean (fun s => ind (s < z)),chance hz]

theorem off_diagonal : ∀ᵐ a ∂timeLaw, a.1 ≠ 1-a.2 := by
  have : NullSingletonClass uniform := by unfold uniform; infer_instance
  refine (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun measurable_fst (measurable_const.sub measurable_snd)).compl).mpr ?_
  filter_upwards with z
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := uniform) (1-z))] with t ht
  change t ≠ 1-z at ht
  exact fun h => ht (by change z = 1-t at h; linarith)

theorem before_int (hp : Shape F) (x C : ℝ) : Integrable (before F x C) uniform := by
  have hc : ContinuousOn (fun s => C * ((F.plan.r x/2 - s) * (x - F.plan.U s))) unit :=
    continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).mul
      (continuousOn_const.sub hp.cont))
  exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator measurableSet_Iic

theorem before_mean (h : F.base) (hp : Shape F) (x : ℝ) {C : ℝ} (hc : C ∈ unit) :
    (∫ a, upper (before F x C) a ∂timeLaw) ≤ F.l/240 := by
  rw [upper_mean (before_int hp x C)]
  have he (s : ℝ) : s * before F x C s = (Iic (F.plan.r x)).indicator
      (fun s => C*(s*((F.plan.r x/2-s)*(x-F.plan.U s)))) s := by
    by_cases hs : s ≤ F.plan.r x <;> simp [before,hs,mul_left_comm C]
  simp_rw [he]
  rw [integral_indicator measurableSet_Iic, uniform, Measure.restrict_restrict measurableSet_Iic,
    inter_comm, Ioc_inter_Iic, inf_eq_right.mpr (r_mem F x).2,
    ← intervalIntegral.integral_of_le (r_mem F x).1, intervalIntegral.integral_const_mul]
  have hl : 0 ≤ F.l := le_trans (by norm_num) h.2.2.2.2.2.2.1.1
  exact (mul_le_mul_of_nonneg_left (bend h hp x) hc.1).trans
    (mul_le_of_le_one_left (by positivity) hc.2)

end Sharp.Fixed.Loss
