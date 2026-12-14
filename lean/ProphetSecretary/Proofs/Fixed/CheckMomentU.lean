module

public import ProphetSecretary.Proofs.Fixed.CheckMomentExp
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

def T (l s : ℝ) := (s-I l s)/l
def E (l s : ℝ) := (I l s - s*exp (-l*s))/l

theorem integT_deriv (hl : 0 < l) (t : ℝ) (j : ℕ) :
    HasDerivAt (fun s => integT l s j) (t^j*T l t) t := by
  have hh := primitive t (j+1)
  simp only [Nat.cast_add,Nat.cast_one,show (j:ℝ)+1+1 = (j:ℝ)+2 by ring] at hh
  refine ((hh.fun_sub (integI_deriv hl t j)).div_const l).congr_deriv ?_
  unfold T
  ring

theorem integE_deriv (hl : 0 < l) (t : ℝ) (j : ℕ) :
    HasDerivAt (fun s => integE l s j) (t^j*E l t) t := by
  refine (((integI_deriv hl t j).fun_sub (expo_deriv hl t (j+1))).div_const l).congr_deriv ?_
  unfold E
  ring

theorem integE_cut (hl : 0 < l) (a t : ℝ) (j : ℕ) :
    HasDerivAt (fun s => integE l (pos (s-a)) j) ((t-a)^j*E l (pos (t-a))) t := by
  have hd := ((integE_deriv hl (t-a) j).comp t ((hasDerivAt_id' t).sub_const a)).congr_deriv
    (mul_one _)
  have he (s : ℝ) (hs : a ≤ s) : integE l (pos (s-a)) j = integE l (s-a) j := by
    rw [pos,max_eq_left (sub_nonneg.mpr hs)]
  have he' (s : ℝ) (hs : s ≤ a) : integE l (pos (s-a)) j = integE l 0 j := by
    rw [pos,max_eq_right (sub_nonpos.mpr hs)]
  have hz : E l 0 = 0 := by simp [E,I]
  rcases lt_trichotomy t a with h|rfl|h
  · rw [pos,max_eq_right (sub_nonpos.mpr h.le),hz,mul_zero]
    exact (hasDerivAt_const t (integE l 0 j)).congr_of_eventuallyEq
      ((eventually_lt_nhds h).mono fun s hs => he' s hs.le)
  · rw [pos,max_eq_left (sub_nonneg.mpr le_rfl)]
    have hu : HasDerivWithinAt (fun s => integE l (pos (s-t)) j)
        ((t-t)^j*E l (t-t)) (Iic t) t := by
      rw [sub_self,hz,mul_zero]
      exact (hasDerivAt_const t (integE l 0 j)).hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall (fun s hs => he' s hs)) (he' _ le_rfl)
    have hv : HasDerivWithinAt (fun s => integE l (pos (s-t)) j)
        ((t-t)^j*E l (t-t)) (Ici t) t :=
      hd.hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall (fun s hs => he s hs)) (he _ le_rfl)
    exact (hu.union hv).hasDerivAt (by rw [Iic_union_Ici]; exact Filter.univ_mem)
  rw [pos,max_eq_left (sub_nonneg.mpr h.le)]
  exact hd.congr_of_eventuallyEq ((eventually_gt_nhds h).mono fun s hs => he s hs.le)

theorem SU (hl : 0 < l) (ha : 0 < a) (s : ℝ) :
    s*(affine l a).U s = T l s + E l (pos (s-a)) := by
  rcases eq_or_ne s 0 with rfl|hs
  · simp [pos,max_eq_right (neg_nonpos.mpr ha.le),T,E,I]
  change s * ((s-I l s + I l (pos (s-a)) - pos (s-a)*exp (-l*pos (s-a)))/(s*l)) = _
  unfold T E
  field_simp
  ring

theorem Up0_deriv (hl : 0 < l) (ha : 0 < a) (s : ℝ) :
    HasDerivAt (Up0 l a) (s*(affine l a).U s) s := by
  refine ((integT_deriv hl s 0).fun_add (integE_cut hl a s 0)).congr_deriv ?_
  simp only [pow_zero,one_mul,SU hl ha]

theorem Up1_deriv (hl : 0 < l) (ha : 0 < a) (s : ℝ) :
    HasDerivAt (Up1 l a) (s*(s*(affine l a).U s)) s := by
  refine (((integT_deriv hl s 1).fun_add (integE_cut hl a s 1)).fun_add
    ((integE_cut hl a s 0).const_mul a)).congr_deriv ?_
  rw [SU hl ha]
  ring

theorem Up0_zero (l : ℝ) (ha : 0 < a) : Up0 l a 0 = 0 := by
  simp [Up0,integT,integI,integE,pos,expo_zero,max_eq_right (neg_nonpos.mpr ha.le)]

theorem Up1_zero (l : ℝ) (ha : 0 < a) : Up1 l a 0 = 0 := by
  simp [Up1,integT,integI,integE,pos,expo_zero,max_eq_right (neg_nonpos.mpr ha.le)]

end Sharp.Fixed.CheckMoment
