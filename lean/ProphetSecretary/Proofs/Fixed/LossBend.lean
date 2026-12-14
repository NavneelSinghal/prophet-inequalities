module

public import ProphetSecretary.Proofs.Fixed.LossPending
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical
namespace Sharp.Fixed.Loss


/-! The pending integral of fix.tex:835–888. Using the secant of
U(s) + λs²/2 through R/2 and R has the same effect as comparing slopes
after integrating by parts. The term in its slope integrates to zero. -/

variable {F : Reduction} {R x : ℝ}

def poly (l R d m s : ℝ) :=
  s * ((R/2 - s) * (d + m*(R-s) + l*(s^2-R^2)/2))

theorem poly_int (l R d m : ℝ) :
    (∫ s in (0:ℝ)..R, poly l R d m s) = l*R^5/240 - d*R^3/12 := by
  let c := d + m*R - l*R^2/2
  have he : poly l R d m = fun s =>
      R*c/2*s^1 - (c+R*m/2)*s^2 + (m+R*l/4)*s^3 - l/2*s^4 := by
    funext s; unfold poly c; ring
  have hi (a : ℝ) (n : ℕ) : IntervalIntegrable (fun s => a*s^n) volume 0 R :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [he, intervalIntegral.integral_sub
    (((hi _ _).sub (hi _ _)).add (hi _ _)) (hi _ _),
    intervalIntegral.integral_add ((hi _ _).sub (hi _ _)) (hi _ _),
    intervalIntegral.integral_sub (hi _ _) (hi _ _)]
  simp only [intervalIntegral.integral_const_mul,integral_pow,c]
  norm_num
  ring

theorem poly_cont (l R d m : ℝ) : Continuous (poly l R d m) := by unfold poly; fun_prop

theorem secant_bound (hp : Shape F) (hr : R ∈ unit) (hR : 0 < R) (x : ℝ) :
    ∃ m : ℝ, ∀ s ∈ Ioo (0:ℝ) R,
      s * ((R/2 - s)*(x-F.plan.U s)) ≤ poly F.l R (x-F.plan.U R) m s := by
  let f := fun u => F.plan.U u + F.l*u^2/2
  let m := (f (R/2) - f R) / (R/2-R)
  have hc : ConvexOn ℝ unit f := hp.bend
  have hm : R/2 ∈ unit := ⟨by linarith, by linarith [hr.2]⟩
  have ht : R/2 ≠ R := by linarith
  refine ⟨m,fun s hs => ?_⟩
  have hu : s ∈ unit := ⟨hs.1.le,hs.2.le.trans hr.2⟩
  unfold poly
  apply mul_le_mul_of_nonneg_left _ hs.1.le
  rcases le_total s (R/2) with hle | hge
  · have hh : (f s - f R) / (s-R) ≤ m := hc.secant_mono hr hu hm hs.2.ne ht hle
    have hh' := (div_le_iff_of_neg (sub_neg.mpr hs.2)).mp hh
    unfold f at hh'
    exact mul_le_mul_of_nonneg_left (by linarith only [hh']) (sub_nonneg.mpr hle)
  · have hh : m ≤ (f s - f R) / (s-R) := hc.secant_mono hr hm hu ht hs.2.ne hge
    have hh' := (le_div_iff_of_neg (sub_neg.mpr hs.2)).mp hh
    unfold f at hh'
    exact mul_le_mul_of_nonpos_left (by linarith only [hh']) (sub_nonpos.mpr hge)

theorem bend (h : F.base) (hp : Shape F) (x : ℝ) :
    (∫ s in (0:ℝ)..F.plan.r x, s * ((F.plan.r x/2-s)*(x-F.plan.U s))) ≤ F.l/240 := by
  have hl : 0 < F.l := lt_of_lt_of_le (by norm_num) h.2.2.2.2.2.2.1.1
  have hr := r_mem F x
  rcases hr.1.eq_or_lt with hz | hR
  · rw [← hz, intervalIntegral.integral_same]
    positivity
  obtain ⟨m,hm⟩ := secant_bound hp hr hR x
  have hi : IntervalIntegrable (fun s => s * ((F.plan.r x/2-s)*(x-F.plan.U s)))
      volume 0 (F.plan.r x) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hR.le]
    have hc := hp.cont.mono (Icc_subset_Icc le_rfl hr.2)
    exact continuousOn_id.mul ((continuousOn_const.sub continuousOn_id).mul (continuousOn_const.sub hc))
  refine (intervalIntegral.integral_mono_on_of_le_Ioo hR.le hi
    ((poly_cont _ _ _ _).intervalIntegrable _ _) hm).trans ?_
  rw [poly_int]
  have h0 := sub_nonneg.mpr (r_value hp hR)
  have h1 : F.plan.r x ^ 5 ≤ 1 := pow_le_one₀ hr.1 hr.2
  linarith only [mul_le_mul_of_nonneg_left h1 hl.le, mul_nonneg h0 (pow_nonneg hR.le 3)]

end Sharp.Fixed.Loss
