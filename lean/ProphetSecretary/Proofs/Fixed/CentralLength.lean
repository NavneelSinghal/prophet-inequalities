module

public import ProphetSecretary.Proofs.Fixed.CentralData
public import ProphetSecretary.Proofs.Fixed.CopyHazard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.Central
open Loss
variable {F : Reduction} {ν : Law} {z t x : ℝ} {i : ℕ}
attribute [local instance] uniform_prob

/-! fix.tex:1131–1144. Each monotone price gives one initial
interval of eligibility in remaining time. Before and after the
distinguished clock we use the appropriate portions of these two
intervals. -/

theorem cut_parts {f : Fn} (hf : MonotoneOn f unit) (x : ℝ) (hz : z ∈ unit) :
    let r := ∫ u in (0:ℝ)..1, ind (f u < x)
    (∫ u in (0:ℝ)..z, ind (f u < x)) = min r z ∧
    (∫ u in z..1, ind (f u < x)) = pos (r-z) := by
  intro r
  have he : r = _ := cut_split hf x hz
  rcases lt_or_ge (f z) x with hlt | hge
  · have hh : r = _ := cut_hi hf hz hlt
    have hu : z ≤ r := hh.ge.trans' (le_add_of_nonneg_right
      (intervalIntegral.integral_nonneg hz.2 fun _ _ => (ind_mem _).1))
    rw [min_eq_right hu,pos,max_eq_left (sub_nonneg.mpr hu)]
    constructor <;> linarith only [he,hh]
  have hu : r ≤ z := cut_lo hf hz hge
  have hw : (∫ u in z..1, ind (f u < x)) = 0 := by
    refine (intervalIntegral.integral_congr (g:=fun _ => 0) ?_).trans (by simp)
    rw [uIcc_of_le hz.2]
    intro u hu
    simp [ind,not_lt.mpr (hge.trans (hf hz ⟨hz.1.trans hu.1,hu.2⟩ hu.1))]
  rw [min_eq_left hu,pos,max_eq_right (sub_nonpos.mpr hu)]
  exact ⟨by linarith only [he,hw], hw⟩

theorem length_at_stop {p : Schedule} (hu : MonotoneOn p.U unit)
    (hv : MonotoneOn p.v unit) (hle : ∀ s ∈ unit, p.v s ≤ p.U s)
    (x : ℝ) (hz : z ∈ unit) : p.b z (p.stop z) x = p.totalLength x z := by
  have hr : p.r x ≤ p.h x := intervalIntegral.integral_mono_on zero_le_one
    (cut_int hu x ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ zero_le_one)
    (cut_int hv x ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ zero_le_one)
    (fun s hs => ind_le (fun h => (hle s hs).trans_lt h))
  let f := fun u => if z < u then p.U u else p.v u
  have hm : MonotoneOn f unit := by
    intro u hu' v hv' huv
    unfold f
    split_ifs with h₁ h₂ h₂
    · exact hu hu' hv' huv
    · exact False.elim (h₂ (h₁.trans_le huv))
    · exact (hle u hu').trans (hu hu' hv' huv)
    · exact hv hu' hv' huv
  have he : p.b z (p.stop z) x =
      ∫ u in (1-p.stop z)..1, ind (f u < x) := by
    have hh := intervalIntegral.integral_comp_sub_left (a:=0) (b:=p.stop z)
      (fun u => ind (f u < x)) 1
    rw [sub_zero] at hh
    rw [← hh]
    simp only [Schedule.b,Schedule.W,f,lt_sub_iff_add_lt,add_comm z]
  have hp : (∫ u in z..1, ind (f u < x)) = pos (p.r x-z) := by
    refine Eq.trans ?_ (cut_parts hu x hz).2
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le hz.2]
    filter_upwards with u hu'
    simp [f,hu'.1]
  have hs : (∫ u in (0:ℝ)..z, ind (f u < x)) = min (p.h x) z := by
    refine Eq.trans ?_ (cut_parts hv x hz).1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hz.1]
    intro u hu'
    simp [f,not_lt.mpr hu'.2]
  rw [he,Schedule.stop,Schedule.totalLength]
  split
  · rw [sub_sub_cancel,hp]
  rw [sub_self,cut_split hm x hz,hs,hp]
  rcases le_total z (p.r x) with h|h
  · rw [min_eq_right (h.trans hr),max_eq_left h,pos,max_eq_left (sub_nonneg.mpr h)]
    ring
  rw [max_eq_right (le_min hr h),pos,max_eq_right (sub_nonpos.mpr h),add_zero]

theorem affine_length (h : F.base) (x : ℝ) (hz : z ∈ unit) :
    let p := affine F.l F.a
    p.b z (p.stop z) x = p.totalLength x z := by
  have hh := Linear.bellman (Gain.l_pos h) (by linarith [h.2.2.2.2.2.2.1.2] : F.l < 1)
    h.2.2.2.2.2.2.2.1
  exact length_at_stop hh.mono hh.spent hh.order x hz


/-- The factor 1/2 is the area of ordered pairs of eligible times.
Integrate the derivative of the square of the accumulated length.
This also covers discontinuous eligibility indicators. -/
theorem ordered_pairs {f : Fn} (_ht : 0 ≤ t) (hi : IntervalIntegrable f volume 0 t) :
    (∫ v in (0:ℝ)..t, (∫ u in (0:ℝ)..v, f u) * f v) =
      (∫ v in (0:ℝ)..t, f v)^2 / 2 := by
  let b := fun v => ∫ u in (0:ℝ)..v, f u
  have hb : AbsolutelyContinuousOnInterval b 0 t :=
    hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hd : ∀ᵐ v : ℝ, v ∈ uIoc (0:ℝ) t →
      deriv (fun v => b v * b v) v = 2 * (b v * f v) := by
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hi] with v hv hv'
    have hh : HasDerivAt b (f v) v :=
      hv (uIoc_subset_uIcc hv') 0 left_mem_uIcc
    rw [(hh.fun_mul hh).deriv]
    ring
  have he := (hb.fun_mul hb).integral_deriv_eq_sub
  rw [intervalIntegral.integral_congr_ae hd, intervalIntegral.integral_const_mul,
    show b 0 = 0 from intervalIntegral.integral_same,zero_mul,sub_zero] at he
  change (∫ v in (0:ℝ)..t, b v * f v) = (b t)^2 / 2
  linarith only [he]

theorem eligible_int (hr : Regular F) (z x : ℝ) (ht : t ∈ unit) :
    IntervalIntegrable (fun u => ind (F.plan.W z u < x)) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  refine Integrable.congr (f:=fun u => ind (W F (z,u) < x))
    (Integrable.of_bound (ind_meas (measurableSet_lt
      ((W_meas hr).comp (measurable_const.prodMk measurable_id)) measurable_const)).aestronglyMeasurable
      1 (.of_forall fun _ => ind_norm _)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  simp only [W_eq (show u ∈ unit from ⟨hu.1.le,hu.2.trans ht.2⟩)]

theorem square_length (hr : Regular F) (z x : ℝ) (ht : t ∈ unit) :
    (∫ v in (0:ℝ)..t, F.plan.b z v x * ind (F.plan.W z v < x)) =
      (F.plan.b z t x)^2 / 2 :=
  ordered_pairs ht.1 (eligible_int hr z x ht)

theorem length_le (h : F.base) (hr : Regular F)
    (hu : ∀ s ∈ unit, (affine F.l F.a).U s ≤ F.plan.U s)
    (hv : ∀ s ∈ unit, (affine F.l F.a).v s ≤ F.plan.v s)
    (x : ℝ) (hz : z ∈ unit) :
    F.plan.b z (F.plan.stop z) x ≤ (affine F.l F.a).totalLength x z := by
  let p := affine F.l F.a
  have ht := stop_mem F.plan hz
  have hi : IntervalIntegrable (fun u => ind (p.W z u < x)) volume 0 (F.plan.stop z) := by
    have hm : Measurable (p.W z) := by
      unfold p affine Schedule.W I pos
      apply Measurable.ite (measurableSet_lt measurable_id measurable_const) <;> fun_prop
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    exact Integrable.of_bound (ind_meas (measurableSet_lt hm measurable_const)).aestronglyMeasurable
      1 (.of_forall fun _ => ind_norm _)
  refine le_trans ?_ (affine_length h x hz).le
  refine intervalIntegral.integral_mono_on ht.1 (eligible_int hr z x ht) hi ?_
  intro v hv'
  have hs := one_sub_mem (show v ∈ unit from ⟨hv'.1,hv'.2.trans ht.2⟩)
  apply ind_le
  intro hh
  refine lt_of_le_of_lt ?_ hh
  simp only [Schedule.W]
  split
  · exact hu _ hs
  exact hv _ hs

end Sharp.Fixed.Central

