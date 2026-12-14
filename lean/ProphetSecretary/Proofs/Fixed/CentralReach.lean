module

public import ProphetSecretary.Proofs.Fixed.CentralLength
public import ProphetSecretary.Proofs.Fixed.CentralMoments
public import ProphetSecretary.Proofs.Fixed.LossStream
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

/-- The probability of detecting at least one exceedance is at least the
probability of detecting the first such exceedance. Here each is detected
with probability b, and insertion into the product adds a nonnegative gap. -/
theorem detect {ι : Type} (S : Finset ι) {p : ι → ℝ} (hp : ∀ i, p i ∈ unit)
    {b : ℝ} (hb : b ∈ unit) :
    (∏ i ∈ S, (1-b*p i)) ≤ 1 - (1-∏ i ∈ S, (1-p i))*b := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have hn : 0 ≤ 1-b*p i :=
      sub_nonneg.mpr ((mul_le_of_le_one_left (hp i).1 hb.2).trans (hp i).2)
    refine (mul_le_mul_of_nonneg_left ih hn).trans ?_
    have ht : (∏ j ∈ S, (1-p j)) ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ => sub_nonneg.mpr (hp j).2) fun j _ =>
        sub_le_self _ (hp j).1
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg hb.1 (sub_nonneg.mpr hb.2))
      (hp i).1) (sub_nonneg.mpr ht)]

theorem qualifies_lower (h : F.base) (hr : Regular F) (hi : i ∈ F.labels)
    (x z : ℝ) (ht : t ∈ unit) :
    F.plan.b z t x * F.tail i (F.d+F.G*x) ≤ F.qualifies i z t := by
  rw [Schedule.b,← intervalIntegral.integral_mul_const, Reduction.qualifies]
  refine intervalIntegral.integral_mono_on ht.1 ((eligible_int hr z x ht).mul_const _)
    ((Copy.tail_int h hr hi z).mono_set ?_) ?_
  · rw [uIcc_of_le ht.1,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl ht.2
  intro u _
  have := Loss.prob h hi
  by_cases hu : F.plan.W z u < x
  · simp only [ind, ite_eq_left hu, one_mul]
    exact measureReal_mono (Ioi_subset_Ioi
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu.le (scale_pos h).le)))
  simp only [ind, ite_eq_right hu, zero_mul]
  exact measureReal_nonneg

theorem survive_bound (h : F.base) (hr : Regular F) (hx : 0 ≤ x)
    (z : ℝ) (ht : t ∈ unit) :
    F.survive F.labels z t ≤
      1 - (1 - exp (-(F.logTotal.real (Ioi (F.d + F.G*x))))) * F.plan.b z t x := by
  let := (Copy.finite_labels h).fintype
  let y := F.d + F.G*x
  have hy : 0 ≤ y := add_nonneg (d_pos h).le (mul_nonneg (scale_pos h).le hx)
  let p (i : F.labels) := F.tail i.val y
  have hp : ∀ i, p i ∈ unit := fun i =>
    ⟨(tail_mem h i.property hy).1, (tail_mem h i.property hy).2.trans (success_mem h i.property).2.le⟩
  have hb : F.plan.b z t x ∈ unit := by
    rw [← duration_eq ht]
    exact duration_mem F _ x
  have he : exp (-(F.logTotal.real (Ioi y))) = ∏ i : F.labels, (1-p i) := by
    rw [Copy.total_tail h hy,tsum_fintype,← Finset.sum_neg_distrib,Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    rw [Reduction.logTail,neg_neg,Real.exp_log (sub_pos.mpr
      ((tail_mem h i.property hy).2.trans_lt (success_mem h i.property).2))]
  rw [Reduction.survive,tprod_fintype,he]
  refine le_trans ?_ (detect Finset.univ hp hb)
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro j _
    rw [← qual_eq ht]
    exact sub_nonneg.mpr (qual_mem h hr j.property _).2
  intro j _
  exact sub_le_sub_left (qualifies_lower h hr j.property x z ht) _


theorem integrand_nonneg (h : F.base) (hr : Regular F)
    (z y : ℝ) (ht : t ∈ unit) :
    0 ≤ F.survive F.labels z t * ind (F.threshold z t < y) := by
  rw [← survive_eq ht]
  exact mul_nonneg (survive_mem h hr Subset.rfl _).1 (ind_mem _).1

theorem pathwise (h : F.base) (hr : Regular F) (hx : 0 ≤ x) (hz : z ∈ unit) :
    (∫ t in (0:ℝ)..F.plan.stop z, F.survive F.labels z t *
      ind (F.threshold z t < F.d + F.G*x)) ≤
    F.plan.b z (F.plan.stop z) x - (1 - exp (-(F.logTotal.real (Ioi (F.d + F.G*x))))) *
      ((F.plan.b z (F.plan.stop z) x)^2/2) := by
  let k := 1 - exp (-(F.logTotal.real (Ioi (F.d + F.G*x))))
  have ht := stop_mem F.plan hz
  have hf := eligible_int hr z x ht
  have hb : AbsolutelyContinuousOnInterval (fun t => F.plan.b z t x) 0 (F.plan.stop z) :=
    hf.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hi := hf.continuousOn_mul hb.continuousOn
  rw [← square_length hr z x ht,← intervalIntegral.integral_const_mul,
    show F.plan.b z (F.plan.stop z) x =
      (∫ t in (0:ℝ)..F.plan.stop z, ind (F.plan.W z t < x)) from rfl,
    ← intervalIntegral.integral_sub hf (hi.const_mul k),
    intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
  refine integral_mono_of_nonneg ?_ (hf.sub (hi.const_mul k)).1 ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
    exact integrand_nonneg h hr z _ ⟨ht'.1.le, ht'.2.trans ht.2⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
  have he : F.threshold z t < F.d + F.G*x ↔ F.plan.W z t < x := by
    simp only [Reduction.threshold,add_lt_add_iff_left,mul_lt_mul_iff_right₀ (scale_pos h)]
  rw [he]
  have hs := survive_bound h hr hx z (show t ∈ unit from ⟨ht'.1.le,ht'.2.trans ht.2⟩)
  unfold k
  linarith only [mul_le_mul_of_nonneg_right hs (ind_mem (F.plan.W z t < x)).1]

theorem length_increasing {b L k : ℝ} (hb : b ∈ unit) (hL : L ∈ unit)
    (hk : k ∈ unit) (hle : b ≤ L) :
    b - k*(b^2/2) ≤ L - k*(L^2/2) := by
  have hu : (L+b)/2 ≤ 1 := by linarith only [hb.2,hL.2]
  have hp := sub_nonneg.mpr ((mul_le_of_le_one_left
    (div_nonneg (add_nonneg hL.1 hb.1) (show (0:ℝ) ≤ 2 by simp)) hk.2).trans hu)
  linarith only [mul_nonneg (sub_nonneg.mpr hle) hp]

theorem reach (h : F.base) (hν : F.referenceLaw ν)
    (hu : ∀ s ∈ Icc (0:ℝ) 1, (affine F.l F.a).U s ≤ F.plan.U s)
    (hv : ∀ s ∈ Icc (0:ℝ) 1, (affine F.l F.a).v s ≤ F.plan.v s)
    (hx : 0 ≤ x) :
    F.R (F.d + F.G*x) ≤ meanLength F.l F.a x -
      (1 - exp (-(F.logTotal.real (Ioi (F.d + F.G*x))))) * second F.l F.a x := by
  let p := affine F.l F.a
  let k := 1 - exp (-(F.logTotal.real (Ioi (F.d + F.G*x))))
  have hk : k ∈ unit := ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr
    measureReal_nonneg)), sub_le_self _ (exp_pos _).le⟩
  have hr := regular prices_continuous h (Or.inr ⟨ν,hν⟩)
  have hi := ((square_int p x).div_const 2).const_mul k
  unfold meanLength second Reduction.R Schedule.average
  rw [← intervalIntegral.integral_div,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (length_int p x) hi,
    intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
  refine integral_mono_of_nonneg ?_ ((length_int p x).sub hi).1 ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    have ht := stop_mem F.plan (Ioc_subset_Icc_self hz)
    refine intervalIntegral.integral_nonneg ht.1 ?_
    intro t ht'
    exact integrand_nonneg h hr z _ ⟨ht'.1, ht'.2.trans ht.2⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  have hz' : z ∈ unit := Ioc_subset_Icc_self hz
  refine (pathwise h hr hx hz').trans
    (length_increasing ?_ (length_mem p x hz') hk (length_le h hr hu hv x hz'))
  rw [← duration_eq (stop_mem F.plan hz')]
  exact duration_mem F _ x

end Sharp.Fixed.Central
