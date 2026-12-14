module

public import ProphetSecretary.Proofs.IID.AdmissionData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The short residual, iid/lower-bound.tex:257–273. We first factor the
survival integral at the time of rejection to differentiate the probability
of being active after rejection. After the last possible rejection its only
change is exponential decay at the full arrival rate. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
namespace Sharp.IID.Middle

variable {r : Admission.Rule} {l T τ k χ : ℝ}

def Zf (r : Admission.Rule) (l T τ : ℝ) :=
  (∫ t in (0:ℝ)..T, exp (l*t)*r.Φ t) +
    ∫ t in (0:ℝ)..τ, exp (l*t)*(l-r.a t)*r.rejected t

private def area (f : ℝ → ℝ) (t : ℝ) := ∫ x in (0:ℝ)..t, f x
private theorem darea {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (area f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private theorem area_cont {f : ℝ → ℝ} (hf : Continuous f) : Continuous (area f) :=
  continuous_iff_continuousAt.mpr fun t => (darea hf t).continuousAt

private def incoming (r : Admission.Rule) (t : ℝ) := r.Φ t * exp (area r.a t)

private theorem phi_cont (hb : Continuous r.b) : Continuous r.Φ :=
  Real.continuous_exp.comp (area_cont hb).neg

private theorem incoming_cont (ha : Continuous r.a) (hb : Continuous r.b) :
    Continuous (incoming r) :=
  (phi_cont hb).mul (Real.continuous_exp.comp (area_cont ha))

private theorem factor (ha : Continuous r.a) (t : ℝ) :
    r.rejected t = area (incoming r) (min t r.h) * exp (-area r.a t) := by
  have he (s : ℝ) : r.survive s t = incoming r s * exp (-area r.a t) := by
    have hh : area r.a s + (∫ u in s..t, r.a u) = area r.a t :=
      intervalIntegral.integral_add_adjacent_intervals (ha.intervalIntegrable _ _)
        (ha.intervalIntegrable _ _)
    rw [Admission.Rule.survive, incoming, mul_assoc, ← exp_add, ← hh]
    ring_nf
  simp only [Admission.Rule.rejected, he, intervalIntegral.integral_mul_const]
  rfl

theorem rejected_cont (ha : Continuous r.a) (hb : Continuous r.b) :
    Continuous r.rejected := by
  rw [funext (factor ha)]
  exact ((area_cont (incoming_cont ha hb)).comp (continuous_id'.min continuous_const)).mul
    (Real.continuous_exp.comp (area_cont ha).neg)

private theorem deriv_rejected (ha : Continuous r.a) (hb : Continuous r.b)
    {t : ℝ} (ht : t < r.h) :
    HasDerivAt r.rejected (r.Φ t - r.a t * r.rejected t) t := by
  have he := (darea (incoming_cont ha hb) t).mul (darea ha t).neg.exp
  have hs : r.rejected =ᶠ[nhds t] fun u => area (incoming r) u * exp (-area r.a u) := by
    filter_upwards [gt_mem_nhds ht] with u hu
    rw [factor ha, min_eq_left hu.le]
  apply HasDerivAt.congr_of_eventuallyEq _ hs
  rw [factor ha, min_eq_left ht.le]
  convert he using 1
  simp only [incoming, Pi.neg_apply]
  rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero]
  ring

private theorem tail {f : ℝ → ℝ} (hf : Continuous f) {u t : ℝ}
    (ht : t ∈ Icc u 1) (hf' : ∀ x ∈ Icc u 1, f x = l) :
    area f t = area f u + (t-u)*l := by
  have he : (∫ x in u..t, f x) = (t-u)*l := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact fun x hx => hf' x ⟨hx.1,hx.2.trans ht.2⟩
  rw [← he]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm

private theorem weighted (hr : r.Valid l) (ha : Continuous r.a) (hb : Continuous r.b) :
    (∫ t in (0:ℝ)..r.h, exp (l*t)*r.Φ t + exp (l*t)*(l-r.a t)*r.rejected t) =
    exp (l*r.h) * r.rejected r.h := by
  let F := fun t => exp (l*t) * r.rejected t
  have hc : Continuous (fun t => exp (l*t)) := by fun_prop
  have hf : Continuous F := hc.mul (rejected_cont ha hb)
  have he : F 0 = 0 := by
    simp [F, Admission.Rule.rejected, min_eq_left hr.h_mem.1]
  change _ = F r.h
  rw [← show F r.h - F 0 = F r.h by rw [he, sub_zero]]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.h_mem.1 hf.continuousOn
  · intro t ht
    have d := (((hasDerivAt_id' t).const_mul l).exp).mul (deriv_rejected ha hb ht.2)
    convert d using 1
    ring
  exact ((hc.mul (phi_cont hb)).add
    ((hc.mul ((continuous_const (y := l)).sub ha)).mul (rejected_cont ha hb))).intervalIntegrable _ _

private theorem terminal (hr : r.Valid l) (ha : Continuous r.a) (ht : τ ≤ r.h)
    (hA : ∀ t ∈ Icc τ 1, r.a t = l) :
    r.rejected 1 = exp (-l) * (exp (l*r.h) * r.rejected r.h) := by
  rw [factor ha, factor ha, min_eq_right hr.h_mem.2, min_self,
    tail ha (show (1:ℝ) ∈ Icc r.h 1 from ⟨hr.h_mem.2,le_rfl⟩)
      (fun t ht' => hA t ⟨ht.trans ht'.1,ht'.2⟩)]
  calc
    _ = area (incoming r) r.h * exp (-l + (l*r.h + -area r.a r.h)) := by ring_nf
    _ = _ := by rw [exp_add, exp_add]; ring

/-- The probability of taking nothing equals the short integral plus the
constant contribution between the two terminal admission times. -/
theorem short_probability (hr : r.Valid l) (ha : Continuous r.a) (hb : Continuous r.b)
    (ht : τ ≤ T) (hu : T ≤ r.h)
    (hA : ∀ t ∈ Icc τ 1, r.a t = l) (hB : ∀ t ∈ Icc T 1, r.b t = l)
    (hk : k = r.Φ T) :
    r.rejected 1 = exp (-l)*Zf r l T τ + k*exp (-l*(1-T))*(r.h-T) := by
  have hc : Continuous (fun t => exp (l*t)) := by fun_prop
  have hf : Continuous (fun t => exp (l*t)*r.Φ t) := hc.mul (phi_cont hb)
  have hg : Continuous (fun t => exp (l*t)*(l-r.a t)*r.rejected t) := (hc.mul ((continuous_const (y := l)).sub ha)).mul (rejected_cont ha hb)
  have h0 : (∫ t in τ..r.h, exp (l*t)*(l-r.a t)*r.rejected t) = 0 := by
    refine Eq.trans (b := ∫ _ in τ..r.h, (0:ℝ)) ?_ (by simp)
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (ht.trans hu)]
    intro t h
    simp [hA t ⟨h.1,h.2.trans hr.h_mem.2⟩]
  have h1 : (∫ t in T..r.h, exp (l*t)*r.Φ t) = (r.h-T)*(exp (l*T)*k) := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu]
    intro t h
    rw [hk]
    change exp (l*t) * exp (-area r.b t) = exp (l*T) * exp (-area r.b T)
    rw [tail hb ⟨h.1,h.2.trans hr.h_mem.2⟩ hB, ← exp_add, ← exp_add]
    ring_nf
  rw [terminal hr ha (ht.trans hu) hA, ← weighted hr ha hb,
    intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 T)
      (hf.intervalIntegrable _ r.h),
    ← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 τ)
      (hg.intervalIntegrable _ r.h), h0, h1, Zf,
    show -l*(1-T) = -l + l*T by ring, exp_add]
  ring

theorem residual (hr : r.Valid l) (ha : Continuous r.a) (hb : Continuous r.b)
    (hl : 0 < l) (ht : τ ≤ T) (hu : T ≤ r.h)
    (hA : ∀ t ∈ Icc τ 1, r.a t = l) (hB : ∀ t ∈ Icc T 1, r.b t = l)
    (hk : k = r.Φ T) (hh : r.h = T - log χ / l) :
    l*(1-lower-exp (-l)*Zf r l T τ) + k*exp (-l*(1-T))*log χ =
    l*(1-lower-r.rejected 1) := by
  rw [short_probability hr ha hb ht hu hA hB hk, hh]
  field_simp
  ring

end Sharp.IID.Middle
