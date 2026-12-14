module

public import ProphetSecretary.Proofs.Prices.ConditionalSurplus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Average over relative time, ran.tex:915–957. We apply the covariance
inequality to the eligibility probability and the decreasing polynomial
of mean zero. Subtracting the eligibility probability at a zero of
the polynomial makes the integrand nonnegative on both sides. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Prices.Conditional
open PS.Flow

def bracket (a σ Z T u : ℝ) := a/2-Z-T*u*(Z-σ*u/4)

variable {a σ Z T u : ℝ}

theorem bracket_zero (hz : a/2-Z-T*(Z/2-σ/12) = 0) :
    (∫ u in (0:ℝ)..1, bracket a σ Z T u) = 0 := by
  have he : bracket a σ Z T = fun u => (a/2-Z) - (T*Z*u - T*σ/4*u^2) := by
    funext u
    unfold bracket
    ring
  rw [he,intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_id,integral_pow,smul_eq_mul]
  norm_num
  linarith only [hz]

theorem bracket_anti (hs : 0 ≤ σ) (hz : σ/2 ≤ Z) (ht : 0 ≤ T) :
    AntitoneOn (bracket a σ Z T) (Icc 0 1) := by
  intro u hu v hv huv
  have hh : 0 ≤ Z-σ*(u+v)/4 := by
    linarith only [hz,mul_le_mul_of_nonneg_left (add_le_add hu.2 hv.2) hs]
  unfold bracket
  linarith only [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr huv)) hh]

private theorem weighted_nonneg {p f : ℝ → ℝ} (hc : Continuous f)
    (hp : AntitoneOn p (Icc 0 1)) (hf : AntitoneOn f (Icc 0 1))
    (hm : (∫ u in (0:ℝ)..1, f u) = 0) :
    0 ≤ ∫ u in (0:ℝ)..1, p u*f u := by
  have hb : (0:ℝ) ∈ Icc (f 1) (f 0) := by
    have hh := hc.intervalIntegrable (μ := volume) 0 1
    have h₀ := intervalIntegral.integral_mono_on zero_le_one hh intervalIntegrable_const
      (fun u hu => hf (left_mem_Icc.mpr zero_le_one) hu hu.1)
    have h₁ := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hh
      (fun u hu => hf hu (right_mem_Icc.mpr zero_le_one) hu.2)
    rw [hm] at h₀ h₁
    exact ⟨by simpa using h₁,by simpa using h₀⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn hb
  have hpi : IntervalIntegrable p volume 0 1 := AntitoneOn.intervalIntegrable
    (by rwa [uIcc_of_le zero_le_one])
  calc
    _ = ∫ u in (0:ℝ)..1, p t*f u := by rw [intervalIntegral.integral_const_mul,hm,mul_zero]
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on zero_le_one
        ((hc.intervalIntegrable _ _).const_mul _) (hpi.mul_continuousOn hc.continuousOn)
      intro u hu
      rcases le_total u t with hut|htu
      · exact mul_le_mul_of_nonneg_right (hp hu ht hut) (he.ge.trans (hf hu ht hut))
      · exact mul_le_mul_of_nonpos_right (hp ht hu htu) ((hf ht hu htu).trans_eq he)

namespace Plan
variable {P : Plan} {S : State}

theorem eligible_prob_anti (h : P.Good S) :
    AntitoneOn (average S P.eligible) (Icc 0 1) := by
  intro u hu v hv huv
  refine le_trans (avg_mono hv (f := fun A => P.eligible A v)
    (g := fun A => P.eligible A u) (fun _ hA => eligible_anti (h.sub hA) le_rfl hu.1 huv)) ?_
  exact avg_anti (fun _ hA _ hB => eligible_anti (h.sub hA) hB hu.1 le_rfl) hu hv huv

theorem accept_le (h : P.Good S) (hg : P.gen S 1 1 ≤ 1+T) (hu : u ∈ Icc 0 1) :
    average S P.accept u ≤ average S P.eligible u * (1+T*u) := by
  refine le_trans (opposite hu (f := fun A => P.eligible A u) (g := fun A => P.gen A u 1)
    (fun _ hA _ hB => eligible_anti (h.sub hA) hB hu.1 le_rfl)
    (fun _ hA _ hB => gen_mono (h.sub hA) hB hu.1 le_rfl zero_le_one le_rfl)) ?_
  rw [gen_avg]
  refine mul_le_mul_of_nonneg_left ?_ ((avg_const S u 0).ge.trans
    (avg_mono hu (fun _ _ => by unfold eligible ind; split <;> simp)))
  exact (gen_chord h zero_le_one hu).trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (by linarith only [hg]) hu.1) _)

theorem reward_le (h : P.Good S) (hσ : σ ≤ P.r) (hu : u ∈ Icc 0 1) :
    P.a*P.eligible S u + σ*u/2*(P.accept S u-P.eligible S u) ≤
      P.surplus S u+P.tail 1 S u := by
  have hh := b_endpoint h hu.1
  have hgap := mul_le_mul_of_nonneg_right hσ
    (mul_nonneg hu.1 (sub_nonneg.mpr (gen_ge h hu.1 zero_le_one)))
  by_cases he : P.B S u < P.a
  · simp only [accept,surplus,tail,eligible,ind,ite_eq_left he,one_mul,mul_one,pos,
      max_eq_left (sub_nonneg.mpr he.le)]
    linarith only [hh,hgap]
  · simp [accept,surplus,tail,eligible,ind,he,pos,max_eq_right (sub_nonpos.mpr (not_lt.mp he))]

theorem pointwise (h : P.Good S) (hσ : σ ≤ P.r) (hs : 0 ≤ σ) (hz : σ/2 ≤ Z)
    (hg : P.gen S 1 1 ≤ 1+T) (hu : u ∈ Icc 0 1) :
    2*Z * average S P.accept u + 2*(average S P.eligible u * bracket P.a σ Z T u) ≤
      average S P.surplus u + average S (P.tail 1) u := by
  have hh := avg_mono hu (S := S)
    (f := fun A => P.a*P.eligible A u + σ*u/2*(P.accept A u-P.eligible A u))
    (g := fun A => P.surplus A u+P.tail 1 A u) (fun _ hA => reward_le (h.sub hA) hσ hu)
  rw [avg_add,avg_mul,avg_mul,avg_sub,avg_add] at hh
  have hcoef : 0 ≤ 2*Z-σ*u/2 := by linarith only [hz,hs,mul_le_of_le_one_right hs hu.2]
  have hc := mul_le_mul_of_nonneg_left (accept_le h hg hu) hcoef
  change 2*Z*avg S u (fun A => P.accept A u) +
    2*(avg S u (fun A => P.eligible A u)*bracket P.a σ Z T u) ≤
    avg S u (fun A => P.surplus A u) + avg S u (fun A => P.tail 1 A u)
  unfold PS.Flow.average at hc
  unfold avg bracket at *
  linarith only [hh,hc]

theorem ratio (h : P.Good S) (hσ : σ ≤ P.r) (hs : 0 ≤ σ) (hz : σ/2 ≤ Z) (ht : 0 ≤ T)
    (hg : P.gen S 1 1 ≤ 1+T) (hm : P.a/2-Z-T*(Z/2-σ/12) = 0) :
    Z * (∫ u in (0:ℝ)..1, average S P.accept u) ≤
      ∫ u in (0:ℝ)..1, average S P.surplus u := by
  have hc : Continuous (bracket P.a σ Z T) := by unfold bracket; fun_prop
  have hp := eligible_prob_anti h
  have hpi : IntervalIntegrable (average S P.eligible) volume 0 1 :=
    AntitoneOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])
  have hi := hpi.mul_continuousOn (Continuous.continuousOn hc)
  have hh := intervalIntegral.integral_mono_on zero_le_one
    (((R_int h).const_mul (2*Z)).add (hi.const_mul 2))
    ((A_int h).add (tail_int h 1)) (fun _ hu => pointwise h hσ hs hz hg hu)
  rw [intervalIntegral.integral_add ((R_int h).const_mul _) (hi.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (A_int h) (tail_int h 1)] at hh
  have hw := weighted_nonneg hc hp (bracket_anti hs hz ht) (bracket_zero hm)
  linarith only [hh,hw,tail_limit h]

end Plan
end Sharp.Prices.Conditional
