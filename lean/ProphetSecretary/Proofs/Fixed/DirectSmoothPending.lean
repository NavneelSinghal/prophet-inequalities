module

public import ProphetSecretary.Proofs.Fixed.DirectSmoothRank
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Convexity of the pending-price contribution. Expressing the derivative
using the positive part avoids differentiating again at the cutoff. -/

@[expose] public section
noncomputable section
namespace Sharp.Fixed.DirectCheck
open Set MeasureTheory Real Loss Rank

variable {l a x s ρ : ℝ}

private theorem pending_deriv (hl : 0 < l) (ha : 0 < a) (hs : 0 < s) (x : ℝ) :
    HasDerivAt (fun t => t*((affine l a).U t-x))
      (I l s + pos (s-a) * exp (-l*pos (s-a)) - x) s := by
  have he : pos ((affine l a).v s) = I l (pos (s-a)) := by
    rcases le_total s a with h|h
    · rw [pos,max_eq_right ((Linear.v_sign hl).mpr h),pos,max_eq_right (sub_nonpos.mpr h)]
      simp [I]
    · have hp : 0 ≤ (affine l a).v s := div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.le) (sub_nonneg.mpr h)))) hl.le
      rw [pos,max_eq_left hp,pos,max_eq_left (sub_nonneg.mpr h)]
      rfl
  convert (hasDerivAt_id' s).fun_mul ((Linear.U_deriv hl ha hs).sub_const x) using 1
  unfold Linear.slope gap
  rw [he]
  simp only [affine]
  field_simp
  ring

private theorem texp_mono (hl : l ∈ Ioc (0:ℝ) 0.65) {u v : ℝ}
    (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u ≤ v) :
    u * exp (-l*u) ≤ v * exp (-l*v) := by
  have hv' := hu.trans huv
  have hh : l*v ≤ 1 := (mul_le_of_le_one_right hl.1.le hv).trans (by linarith [hl.2])
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-l*(v-u))) hv'
  have he' : u ≤ v * exp (-l*(v-u)) := by
    linarith only [he,mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr huv)]
  refine (mul_le_mul_of_nonneg_right he' (exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← exp_add]
  ring_nf

private theorem pending_convex (hl : l ∈ Ioc (0:ℝ) 0.65) (ha : a ∈ Ioo (0:ℝ) 1) (x : ℝ) :
    ConvexOn ℝ unit (fun s => s * pos ((affine l a).U s - x)) := by
  have hc : ConvexOn ℝ unit (fun s => s * ((affine l a).U s - x)) := by
    refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 1)
      (continuousOn_id.mul ((Linear.U_cont hl.1 ha.1).sub continuousOn_const)) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact (pending_deriv hl.1 ha.1 hs.1 x).differentiableAt.differentiableWithinAt
    intro s hs t ht hst
    rw [interior_Icc] at hs ht
    rw [(pending_deriv hl.1 ha.1 hs.1 x).deriv,(pending_deriv hl.1 ha.1 ht.1 x).deriv]
    refine sub_le_sub (add_le_add ?_ ?_) le_rfl
    · exact div_le_div_of_nonneg_right (sub_le_sub_left (exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hst (neg_nonpos.mpr hl.1.le))) _) hl.1.le
    · exact texp_mono hl (le_max_right _ _)
        (max_le ((sub_le_self _ ha.1.le).trans ht.2.le) zero_le_one)
        (max_le_max (sub_le_sub hst le_rfl) le_rfl)
  refine (hc.sup (convexOn_const 0 (convex_Icc 0 1))).congr ?_
  intro s hs
  change max (s * ((affine l a).U s - x)) 0 = s * pos ((affine l a).U s - x)
  rw [pos,mul_max_of_nonneg _ _ hs.1,mul_zero]

theorem weighted_pending (hl : l ∈ Ioc (0:ℝ) 0.65) (ha : a ∈ Ioo (0:ℝ) 1)
    (hr : 0 ≤ ρ) (x : ℝ) :
    ConvexOn ℝ unit (fun s => exp (-ρ*(1-s)) * (s * pos ((affine l a).U s - x))) := by
  let f := fun s : ℝ => exp (-ρ*(1-s))
  have hm : MonotoneOn f unit := by
    intro u _ v _ huv
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (sub_le_sub_left huv _) (neg_nonpos.mpr hr))
  have hc : ConvexOn ℝ unit f := by
    refine ⟨convex_Icc _ _,?_⟩
    intro u _ v _ α β hα hβ he
    have hh := convexOn_exp.2 (mem_univ (-ρ*(1-u))) (mem_univ (-ρ*(1-v))) hα hβ he
    unfold f
    simp only [smul_eq_mul] at hh ⊢
    rw [show -ρ*(1-(α*u+β*v)) = α*(-ρ*(1-u))+β*(-ρ*(1-v)) by
      linarith only [congrArg (· * ρ) he]]
    exact hh
  have hU := Linear.mono hl.1 (by linarith [hl.2]) ha
  have hm' : MonotoneOn (fun s => s * pos ((affine l a).U s - x)) unit := by
    intro u hu v hv huv
    exact mul_le_mul huv (max_le_max (sub_le_sub (hU hu hv huv) le_rfl) le_rfl)
      (le_max_right _ _) hv.1
  exact hc.mul (pending_convex hl ha x) (fun _ _ => (exp_pos _).le)
    (fun _ hs => mul_nonneg hs.1 (le_max_right _ _)) (hm.monovaryOn hm')

end Sharp.Fixed.DirectCheck
