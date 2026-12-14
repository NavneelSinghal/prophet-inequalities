module

public import ProphetSecretary.Proofs.Fixed.CheckMomentU
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.CheckMoment
open Loss

variable {l a x s b : ℝ}

theorem prefU_deriv (hl : 0 < l) (ha : 0 < a) (x t : ℝ) :
    HasDerivAt (fun s => prefU l a s x) (t*(x-(affine l a).U t)) t := by
  refine ((((hasDerivAt_pow 2 t).const_mul x).div_const 2).fun_sub
    (Up0_deriv hl ha t)).congr_deriv ?_
  norm_num
  ring

theorem prefU_eq (hl : 0 < l) (ha : 0 < a) (hs : s ∈ unit) (x : ℝ) :
    prefU l a s x = ∫ t in (0:ℝ)..s, t*(x-(affine l a).U t) := by
  have hc : ContinuousOn (affine l a).U (uIcc 0 s) := by
    rw [uIcc_of_le hs.1]
    exact (Linear.U_cont hl ha).mono (Icc_subset_Icc le_rfl hs.2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => prefU_deriv hl ha x t)
    (continuousOn_id.mul (continuousOn_const.sub hc)).intervalIntegrable]
  simp [prefU,Up0_zero l ha]

theorem F_eq (hl : 0 < l) (ha : 0 < a) (hs : s ∈ unit) (x : ℝ) :
    F l a s x = ∫ t in (0:ℝ)..s, (s-t)*t*(x-(affine l a).U t) := by
  let f := fun t => s*prefU l a t x - (x*t^3/3-Up1 l a t)
  have hd (t : ℝ) : HasDerivAt f ((s-t)*t*(x-(affine l a).U t)) t := by
    refine (((prefU_deriv hl ha x t).const_mul s).fun_sub
      ((((hasDerivAt_pow 3 t).const_mul x).div_const 3).fun_sub
        (Up1_deriv hl ha t))).congr_deriv ?_
    norm_num
    ring
  have hc : ContinuousOn (affine l a).U (uIcc 0 s) := by
    rw [uIcc_of_le hs.1]
    exact (Linear.U_cont hl ha).mono (Icc_subset_Icc le_rfl hs.2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (((continuousOn_const.sub continuousOn_id).mul continuousOn_id).mul
      (continuousOn_const.sub hc)).intervalIntegrable]
  simp [f,prefU,F,Up1_zero l ha,Up0_zero l ha]
  ring

theorem prefV_eq (hl : 0 < l) (_ha : 0 < a) (hs : s ∈ unit) (x : ℝ) (hb : b ∈ unit) :
    prefV l a s x b = ∫ t in (0:ℝ)..s, (1-max b t)*(x-(affine l a).v t) := by
  let f := fun t => (1-max b t)*(x-(affine l a).v t)
  have hc : Continuous f := by simp only [f,affine,I]; fun_prop
  have h₀ (v : ℝ) (hv : v ∈ Icc 0 b) :
      (∫ t in (0:ℝ)..v, f t) = (1-b)*pref l a v x 0 := by
    rw [pref_eq hl,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hv.1]
    intro t ht
    simp [f,max_eq_left (ht.2.trans hv.2)]
  unfold prefV
  change _ = ∫ t in (0:ℝ)..s, f t
  split
  next h => exact (h₀ s ⟨hs.1,h⟩).symm
  next h =>
    let g := fun t => pref l a t x 0 - pref l a t x 1
    have hg (t : ℝ) : HasDerivAt g ((1-t)*(x-(affine l a).v t)) t := by
      refine ((pref_deriv hl a x t 0).fun_sub (pref_deriv hl a x t 1)).congr_deriv ?_
      ring
    have he : (∫ t in b..s, f t) = g s - g b := by
      have hh : (∫ t in b..s, f t) = ∫ t in b..s, (1-t)*(x-(affine l a).v t) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (le_of_not_ge h)]
        intro t ht
        simp [f,max_eq_right ht.1]
      rw [hh,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t)
        (Continuous.intervalIntegrable (by simp only [affine,I]; fun_prop) _ _)]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 b)
      (hc.intervalIntegrable b s),h₀ b ⟨hb.1,le_rfl⟩,he]
    unfold g
    ring

end Sharp.Fixed.CheckMoment
