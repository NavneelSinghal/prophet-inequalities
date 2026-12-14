module

public import ProphetSecretary.Proofs.IID.Middle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The two rank intervals of the middle policy in iid/lower-bound.tex.
The argument allows distinct one-sided derivatives at their shared endpoint. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
namespace Sharp.IID.Middle

variable {r : Admission.Rule} {l c : ℝ} {θ S k : ℝ → ℝ}

private theorem eq_of_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) : f b = f a := by
  rcases hab.eq_or_lt with h|h
  · rw [h]
  obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) h hc hd
  rw [eq_div_iff (sub_pos.mpr h).ne', zero_mul] at he
  exact sub_eq_zero.mp he.symm

/-- Two applications of the mean value theorem, with a possible change of
equations at rank c. -/
theorem eq_on_pieces {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 l))
    (hd : ∀ x ∈ Ioo 0 l, x ≠ c → HasDerivAt f 0 x)
    {v : ℝ} (hv : v ∈ Icc 0 l) : f v = f 0 := by
  rcases le_or_gt v c with h|h
  · exact eq_of_zero hv.1 (hc.mono (Icc_subset_Icc_right hv.2))
      fun x hx => hd x ⟨hx.1,hx.2.trans_le hv.2⟩ (hx.2.trans_le h).ne
  rcases le_or_gt c 0 with h'|h'
  · exact eq_of_zero hv.1 (hc.mono (Icc_subset_Icc_right hv.2))
      fun x hx => hd x ⟨hx.1,hx.2.trans_le hv.2⟩ (h'.trans_lt hx.1).ne'
  exact (eq_of_zero h.le (hc.mono (Icc_subset_Icc h'.le hv.2))
    (fun x hx => hd x ⟨h'.trans hx.1,hx.2.trans_le hv.2⟩ hx.1.ne')).trans
    (eq_of_zero h'.le (hc.mono (Icc_subset_Icc_right (h.le.trans hv.2)))
      fun x hx => hd x ⟨hx.1,(hx.2.trans h).trans_le hv.2⟩ hx.2.ne)

/-- The pending and rejected time equations with the splice at c = l - δ.
The inverse and constant extension are the defining properties of b. -/
structure Equations (r : Admission.Rule) (l c : ℝ) (θ S k : ℝ → ℝ) : Prop where
  bc : Continuous r.b
  θc : ContinuousOn θ (Icc 0 l)
  Sc : ContinuousOn S (Icc 0 l)
  kc : ContinuousOn k (Icc 0 l)
  θ0 : θ 0 = 0
  k0 : k 0 = 1
  kp : ∀ v ∈ Icc 0 l, 0 < k v
  θu : ∀ v ∈ Icc 0 l, θ v < 1
  inv : ∀ v ∈ Ioo 0 l, r.b (θ v) = v
  tail : ∀ t ∈ Icc (θ l) 1, r.b t = l
  ode : ∀ v ∈ Ioo 0 l, v ≠ c → ∃ w : ℝ,
    let ω := (lower * exp (-v) - r.rejected (S v) * w) / (1 - θ v)
    HasDerivAt S w v ∧ HasDerivAt θ (ω / k v) v ∧ HasDerivAt k (-v * ω) v

namespace Equations

theorem Φθ (h : Equations r l c θ S k) {v : ℝ} (hv : v ∈ Icc 0 l) :
    r.Φ (θ v) = k v := by
  let F := fun t => ∫ x in (0:ℝ)..t, r.b x
  have hf : Continuous F :=
    intervalIntegral.continuous_primitive (fun _ _ => h.bc.intervalIntegrable _ _) _
  have hg : ContinuousOn (fun x => F (θ x) + log (k x)) (Icc 0 l) :=
    (hf.comp_continuousOn h.θc).add (h.kc.log (fun x hx => (h.kp x hx).ne'))
  have hd (x) (hx : x ∈ Ioo 0 l) (hne : x ≠ c) :
      HasDerivAt (fun y => F (θ y) + log (k y)) 0 x := by
    obtain ⟨_,_,ht,hk⟩ := h.ode x hx hne
    have dF : HasDerivAt F (r.b (θ x)) (θ x) :=
      intervalIntegral.integral_hasDerivAt_right (h.bc.intervalIntegrable _ _)
        h.bc.stronglyMeasurable.stronglyMeasurableAtFilter h.bc.continuousAt
    rw [h.inv x hx] at dF
    exact ((dF.comp x ht).add (hk.log (h.kp x (Ioo_subset_Icc_self hx)).ne')).congr_deriv
      (by ring)
  have he := eq_on_pieces hg hd hv
  change F (θ v) + log (k v) = F (θ 0) + log (k 0) at he
  have hz : F 0 = 0 := by simp [F]
  rw [h.θ0,h.k0,hz,log_one,add_zero] at he
  change exp (-F (θ v)) = _
  rw [show -F (θ v) = log (k v) by linarith only [he], exp_log (h.kp v hv)]

theorem Φ_cont (h : Equations r l c θ S k) : Continuous r.Φ :=
  Real.continuous_exp.comp (intervalIntegral.continuous_primitive
    (μ := volume) (fun _ _ => h.bc.intervalIntegrable _ _) 0).neg

private theorem left_cont {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun t => ∫ x in t..1, f x) := by
  have he (t : ℝ) : (∫ x in t..1, f x) = -(∫ x in (1:ℝ)..t, f x) :=
    intervalIntegral.integral_symm _ _
  simp_rw [he]
  exact (intervalIntegral.continuous_primitive
    (μ := volume) (fun _ _ => hf.intervalIntegrable _ _) 1).neg

theorem mass (h : Equations r l c θ S k) (hp : Continuous r.rejected)
    (v : ℝ) (hv : v ∈ Icc 0 l) :
    r.density θ S 0 - r.density θ S v = lower * (1-exp (-v)) := by
  have hf : Continuous (fun t => (1-t) * r.Φ t) :=
    (continuous_const.sub continuous_id').mul h.Φ_cont
  let F := fun y => r.density θ S y - lower * exp (-y)
  have hc : ContinuousOn F (Icc 0 l) :=
    (((left_cont hf).comp_continuousOn h.θc).add
      ((left_cont hp).comp_continuousOn h.Sc)).sub
        (continuous_const.mul (Real.continuous_exp.comp continuous_id'.neg)).continuousOn
  have hd (x) (hx : x ∈ Ioo 0 l) (hne : x ≠ c) : HasDerivAt F 0 x := by
    obtain ⟨w,hs,ht,_⟩ := h.ode x hx hne
    have d₁ := intervalIntegral.integral_hasDerivAt_left (hf.intervalIntegrable (θ x) 1)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
    have d₂ := intervalIntegral.integral_hasDerivAt_left (hp.intervalIntegrable (S x) 1)
      hp.stronglyMeasurable.stronglyMeasurableAtFilter hp.continuousAt
    have d₃ := (hasDerivAt_id' x).neg.exp.const_mul lower
    have hm := Ioo_subset_Icc_self hx
    refine (((d₁.comp x ht).add (d₂.comp x hs)).sub d₃).congr_deriv ?_
    rw [h.Φθ hm]
    have hk := h.kp x hm
    have hu := sub_pos.mpr (h.θu x hm)
    simp only [Pi.neg_apply]
    field_simp
    ring
  have he := eq_on_pieces hc hd hv
  simp only [F,neg_zero,exp_zero,mul_one] at he
  linarith only [he]

end Equations
end Sharp.IID.Middle
