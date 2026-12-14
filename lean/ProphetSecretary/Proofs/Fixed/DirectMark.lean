module

public import ProphetSecretary.Proofs.Fixed.DirectMarkArea
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology
namespace Sharp.Fixed.DirectCheck
open Mark
open Loss
variable {l a x y z s m : ℝ} {f w : Fn}


/-- The mark estimate from fix-num.tex 359–368. The pending and spent
terms have upper curvature 4 and 3. The last term of value is linear. -/
theorem mark (hl : 0 < l) (hu : l ≤ 0.65) (ha : 0 < a) {ρ : ℝ} (hρ : ρ ∈ Icc 0 l) :
    Upper 7 unit (value l a ρ) := by
  let w := fun s => exp (-ρ*(1-s))
  let p := fun s => w s*s
  let q := fun s => w s*(1-s)
  have hc : Continuous w := by unfold w; fun_prop
  have hp : ContinuousOn p unit := hc.continuousOn.mul continuousOn_id
  have hq : ContinuousOn q unit := hc.continuousOn.mul (continuousOn_const.sub continuousOn_id)
  have hw (s) (hs : s ∈ unit) : w s ∈ unit := ⟨(exp_pos _).le,exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.1) (sub_nonneg.mpr hs.2))⟩
  have hU := Linear.U_cont hl ha
  have hv : ContinuousOn (affine l a).v unit :=
    fun s _ => (Linear.v_deriv hl a s).continuousAt.continuousWithinAt
  have hl' : l ≤ 0.7 := hu.trans (by norm_num)
  have h₁ : Upper 4 unit (area p (affine l a).U) := by
    rw [show (4:ℝ) = 1/(1/4) by norm_num]
    exact upper (by norm_num) hU
      (crossing hU (fun _ hs => Linear.U_deriv hl ha hs.1)
        (fun _ hs => pending hl hl' ha hs)) hp (fun s hs =>
        ⟨mul_nonneg (hw s hs).1 hs.1,(mul_le_of_le_one_left hs.1 (hw s hs).2).trans hs.2⟩)
  have h₂ : Upper 3 unit (area q (affine l a).v) := by
    rw [show (3:ℝ) = 1/(1/3) by norm_num]
    exact upper (by norm_num) hv
      (crossing hv (g:=fun t => 1-l*(affine l a).v t) (fun s _ => Linear.v_deriv hl a s)
        (fun _ hs => spent hl hl' ha hs)) hq (fun s hs =>
        ⟨mul_nonneg (hw s hs).1 (sub_nonneg.mpr hs.2),
          (mul_le_of_le_one_left (sub_nonneg.mpr hs.2) (hw s hs).2).trans (sub_le_self _ hs.1)⟩)
  have he (x : ℝ) : correction l a ρ x =
      area p (affine l a).U x + area q (affine l a).v x := by
    unfold correction area
    rw [← intervalIntegral.integral_add (part_int hp hU x) (part_int hq hv x)]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [part,p,q,w]
    ring
  refine ⟨convex_Icc _ _,?_⟩
  intro u hu' v hv' α β hα hβ hab
  have h₃ := h₁.2 hu' hv' hα hβ hab
  have h₄ := h₂.2 hu' hv' hα hβ hab
  simp only [smul_eq_mul,value,he] at h₃ h₄ ⊢
  linarith only [h₃,h₄]

end Sharp.Fixed.DirectCheck
