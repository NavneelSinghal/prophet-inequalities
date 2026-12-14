module

public import ProphetSecretary.Proofs.Fixed.CheckMomentData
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

theorem expo_deriv (hl : 0 < l) (t : ℝ) (j : ℕ) :
    HasDerivAt (fun s => expo l s j) (t^j*exp (-l*t)) t := by
  have he := ((hasDerivAt_id' t).const_mul (-l)).exp
  induction j with
  | zero =>
    refine ((he.const_sub 1).div_const l).congr_deriv ?_
    field_simp
  | succ n ih =>
    refine ((((ih.const_mul (n+1 : ℝ)).fun_sub
      ((hasDerivAt_pow (n+1) t).fun_mul he))).div_const l).congr_deriv ?_
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    field_simp
    ring

theorem expo_zero (l : ℝ) (j : ℕ) : expo l 0 j = 0 := by
  induction j with
  | zero => simp [expo,I]
  | succ n ih => simp [expo,ih]

theorem primitive (t : ℝ) (j : ℕ) :
    HasDerivAt (fun s : ℝ => s^(j+1)/(j+1 : ℝ)) (t^j) t := by
  refine ((hasDerivAt_pow (j+1) t).div_const (j+1 : ℝ)).congr_deriv ?_
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  field_simp

theorem integI_deriv (hl : 0 < l) (t : ℝ) (j : ℕ) :
    HasDerivAt (fun s => integI l s j) (t^j * I l t) t := by
  refine (((primitive t j).fun_sub (expo_deriv hl t j)).div_const l).congr_deriv ?_
  unfold I
  ring

theorem pref_deriv (hl : 0 < l) (a x t : ℝ) (j : ℕ) :
    HasDerivAt (fun s => pref l a s x j) (t^j*(x-(affine l a).v t)) t := by
  have hd := ((primitive t j).const_mul (x+u l a)).fun_sub
    ((integI_deriv hl t j).const_mul (exp (l*a)))
  unfold pref
  simp_rw [mul_div_assoc]
  refine hd.congr_deriv ?_
  change _ = t^j*(x-I l (t-a))
  unfold I u
  rw [show -l*(t-a) = l*a + -l*t by ring,exp_add]
  ring

theorem pref_zero (l a x : ℝ) (j : ℕ) : pref l a 0 x j = 0 := by
  simp [pref,integI,expo_zero]

theorem pref_eq (hl : 0 < l) (a x t : ℝ) (j : ℕ) :
    pref l a t x j = ∫ s in (0:ℝ)..t, s^j*(x-(affine l a).v s) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => pref_deriv hl a x s j)
    (Continuous.intervalIntegrable (by simp only [affine,I]; fun_prop) _ _),pref_zero,sub_zero]

end Sharp.Fixed.CheckMoment
