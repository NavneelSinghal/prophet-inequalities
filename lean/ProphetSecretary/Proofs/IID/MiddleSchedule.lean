module

public import ProphetSecretary.Proofs.IID.MiddleScheduleAnchor
public import ProphetSecretary.Proofs.IID.MiddleResidual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Plug the short residual into the admission equations. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
namespace Sharp.IID.Middle

def surplus (l T K Z : ℝ) :=
  l*(1-lower-exp (-l)*Z) + K*exp (-l*(1-T))*log (χ l T K)

namespace Equations

variable {r : Admission.Rule} {l c : ℝ} {θ S k : ℝ → ℝ}

theorem implements_integral (h : Equations r l c θ S k) (hl : 0 < l)
    (hr : r.Valid l) (ht : r.Times l θ S) (ha : Continuous r.a)
    (hχ : χ l (θ l) (k l) < 1) (hh : r.h = θ l - log (χ l (θ l) (k l))/l)
    (hu : S l ≤ θ l) (hA : ∀ t ∈ Icc (S l) 1, r.a t = l) :
    Implements l (surplus l (θ l) (k l) (Zf r l (θ l) (S l))) := by
  have hh' : θ l ≤ r.h := by
    rw [hh]
    exact (threshold_mem hl (h.kp _ (right_mem_Icc.mpr hl.le)) hχ).1.le
  exact h.implements hl hr ht (rejected_cont ha h.bc) hχ hh
    (residual hr ha h.bc hl hu hh' hA h.tail (h.Φθ (right_mem_Icc.mpr hl.le)).symm hh)

/-- The extra differential equation used to compute Z. The condition on w
covers both the flat branch of S and the delayed ranks where a inverts S. -/
structure Accumulates (r : Admission.Rule) (l c : ℝ) (θ S Z : ℝ → ℝ) : Prop where
  S0 : S 0 = 0
  Z0 : Z 0 = 0
  Zc : ContinuousOn Z (Icc 0 l)
  ode : ∀ v ∈ Ioo 0 l, v ≠ c → ∀ w, HasDerivAt S w v →
    (w = 0 ∨ r.a (S v) = v) ∧
    HasDerivAt Z (exp (l*θ v) * ((lower * exp (-v) - r.rejected (S v) * w) / (1 - θ v))
      + exp (l*S v)*(l-v)*r.rejected (S v)*w) v

variable {Z : ℝ → ℝ}

theorem accumulated (h : Equations r l c θ S k) (ha : Continuous r.a)
    (hz : Accumulates r l c θ S Z) {v : ℝ} (hv : v ∈ Icc 0 l) :
    Z v = Zf r l (θ v) (S v) := by
  let f := fun t => exp (l*t)*r.Φ t
  let g := fun t => exp (l*t)*(l-r.a t)*r.rejected t
  have he : Continuous (fun t => exp (l*t)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id')
  have hf : Continuous f := he.mul h.Φ_cont
  have hg : Continuous g := (he.mul (continuous_const.sub ha)).mul (rejected_cont ha h.bc)
  let F := fun y => Zf r l (θ y) (S y) - Z y
  have hc : ContinuousOn F (Icc 0 l) :=
    (((intervalIntegral.continuous_primitive
      (μ := volume) (fun _ _ => hf.intervalIntegrable _ _) 0).comp_continuousOn h.θc).add
      ((intervalIntegral.continuous_primitive
        (μ := volume) (fun _ _ => hg.intervalIntegrable _ _) 0).comp_continuousOn h.Sc)).sub hz.Zc
  have hd (x) (hx : x ∈ Ioo 0 l) (hne : x ≠ c) : HasDerivAt F 0 x := by
    obtain ⟨w,hs,ht,_⟩ := h.ode x hx hne
    obtain ⟨hw,hdz⟩ := hz.ode x hx hne w hs
    have d₁ := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 (θ x))
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
    have d₂ := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 (S x))
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
    have hm := Ioo_subset_Icc_self hx
    refine (((d₁.comp x ht).add (d₂.comp x hs)).sub hdz).congr_deriv ?_
    unfold f g
    rw [h.Φθ hm, mul_assoc (exp (l * θ x)), mul_div_cancel₀ _ (h.kp x hm).ne']
    rcases hw with hw|hw <;> simp [hw]
  have hi := eq_on_pieces hc hd hv
  have hh : F 0 = 0 := by simp [F, h.θ0,hz.S0,hz.Z0,Zf]
  exact (sub_eq_zero.mp (hi.trans hh)).symm

/-- The numerical terminal quantities suffice once the admission schedule
obeys its rank equations and the cutoff identities. -/
theorem implements_terminal (h : Equations r l c θ S k) (hl : 0 < l)
    (hr : r.Valid l) (ht : r.Times l θ S) (ha : Continuous r.a)
    (hχ : χ l (θ l) (k l) < 1) (hh : r.h = θ l - log (χ l (θ l) (k l))/l)
    (hu : S l ≤ θ l) (hA : ∀ t ∈ Icc (S l) 1, r.a t = l)
    (hz : Accumulates r l c θ S Z) :
    Implements l (surplus l (θ l) (k l) (Z l)) := by
  rw [h.accumulated ha hz (right_mem_Icc.mpr hl.le)]
  exact h.implements_integral hl hr ht ha hχ hh hu hA

end Equations
end Sharp.IID.Middle
