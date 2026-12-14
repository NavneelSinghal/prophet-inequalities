module

public import ProphetSecretary.Proofs.Fixed.DirectCutoffSpent
public import ProphetSecretary.Proofs.Fixed.DirectParameterMoving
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
namespace Sharp.Fixed.DirectCheck.Cutoff
open Loss Parameter
variable {l a A x y z s m p q ρ : ℝ} {f g : Fn}


/-! Bounds on derivatives with respect to the cutoff, fix-num.tex
380–409. Writing the derivative with the positive part keeps the
join at s = a inside the same estimate. -/

private def tail (l u : ℝ) := I l u - u*exp (-l*u)

private theorem tail_deriv (hl : 0 < l) (t : ℝ) :
    HasDerivAt (fun u => tail l (pos u)) (l*pos t*exp (-l*pos t)) t := by
  have hh (u) : HasDerivAt (tail l) (l*u*exp (-l*u)) u := by
    have he := ((hasDerivAt_id' u).const_mul (-l)).exp
    refine ((((he.const_sub 1).div_const l).fun_sub ((hasDerivAt_id' u).fun_mul he))).congr_deriv ?_
    field_simp
    ring
  rcases lt_trichotomy t 0 with h|rfl|h
  · rw [pos,max_eq_right h.le,mul_zero,zero_mul]
    exact (hasDerivAt_const t (tail l 0)).congr_of_eventuallyEq
      ((eventually_lt_nhds h).mono fun _ ht => congrArg (tail l) (max_eq_right ht.le))
  · rw [pos,max_self,mul_zero,zero_mul]
    have hu : HasDerivWithinAt (fun t => tail l (pos t)) 0 (Iic 0) 0 :=
      (hasDerivAt_const (0:ℝ) (tail l 0)).hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun _ ht => congrArg (tail l) (max_eq_right ht))
        (congrArg (tail l) (max_self _))
    have hv : HasDerivWithinAt (fun t => tail l (pos t)) 0 (Ici 0) 0 := by
      have hd := hh 0
      rw [mul_zero,zero_mul] at hd
      exact hd.hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun _ ht => congrArg (tail l) (max_eq_left ht))
        (congrArg (tail l) (max_self _))
    exact (hu.union hv).hasDerivAt (by rw [Iic_union_Ici]; exact Filter.univ_mem)
  rw [pos,max_eq_left h.le]
  exact (hh t).congr_of_eventuallyEq
    ((eventually_gt_nhds h).mono fun _ ht => congrArg (tail l) (max_eq_left ht.le))

def speed (l s a : ℝ) := pos (s-a) * exp (-l*pos (s-a)) / s

theorem pending_deriv (hl : 0 < l) (s a : ℝ) :
    HasDerivAt (fun t => (affine l t).U s) (-speed l s a) a := by
  have hh := (tail_deriv hl (s-a)).comp a ((hasDerivAt_id' a).const_sub s)
  have he : (fun t => (affine l t).U s) =
      fun t => (s-I l s + tail l (pos (s-t))) / (s*l) := by
    simp [affine,tail,add_sub_assoc]
  rw [he]
  refine (((hh.const_add (s-I l s)).div_const (s*l))).congr_deriv ?_
  unfold speed
  rw [mul_neg_one,neg_div,mul_comm s l,mul_assoc l,mul_div_mul_left _ _ hl.ne']

theorem speed_mem (hl : 0 < l) (hs : 0 ≤ s) (ha : 0 < a) : speed l s a ∈ unit := by
  have ht : 0 ≤ pos (s-a) := le_max_right _ _
  refine ⟨div_nonneg (mul_nonneg ht (exp_pos _).le) hs,?_⟩
  rcases hs.eq_or_lt with rfl|hs
  · simp [speed]
  rw [speed,div_le_iff₀ hs,one_mul]
  exact (mul_le_of_le_one_right ht (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.le) ht))).trans
      (max_le (sub_le_self _ ha.le) hs.le)

theorem speed_diff (hl : 0 < l) (hs : 0 ≤ s) (hpq : p ≤ q) :
    s*(speed l s p - speed l s q) ≤ q-p := by
  rcases hs.eq_or_lt with rfl|hs
  · rw [zero_mul]; exact sub_nonneg.mpr hpq
  have hh : pos (s-q) ≤ pos (s-p) := max_le_max (sub_le_sub_left hpq _) le_rfl
  have ht : pos (s-p)-pos (s-q) ≤ q-p := by
    unfold pos
    rcases le_total (s-p) 0 with h|h
    · rw [max_eq_right h]; linarith [le_max_right (s-q) (0:ℝ)]
    rw [max_eq_left h]; linarith [le_max_left (s-q) (0:ℝ)]
  have he := exp_le_exp.mpr (mul_le_mul_of_nonpos_left hh (neg_nonpos.mpr hl.le))
  have he' : exp (-l*pos (s-p)) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.le) (le_max_right _ _))
  rw [speed,speed,mul_sub,mul_div_cancel₀ _ hs.ne',mul_div_cancel₀ _ hs.ne']
  linarith only [ht,mul_le_of_le_one_right (sub_nonneg.mpr hh) he',
    mul_le_mul_of_nonneg_left he (show 0 ≤ pos (s-q) from le_max_right _ _)]

theorem upper_deriv (hd : ∀ t, HasDerivAt f (g t) t)
    (hu : ∀ p ∈ Icc a A, ∀ q ∈ Icc a A, p ≤ q → g q - g p ≤ m*(q-p)) :
    Upper m (Icc a A) f := by
  have hh (t) : HasDerivAt (fun r => f r - m*r^2/2) (g t - m*t) t := by
    refine ((hd t).fun_sub (((hasDerivAt_pow 2 t).const_mul m).div_const 2)).congr_deriv ?_
    ring
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc a A)
    (fun t _ => (hh t).continuousAt.continuousWithinAt)
    (fun t _ => (hh t).differentiableAt.differentiableWithinAt) ?_
  intro p hp q hq hpq
  rw [(hh q).deriv,(hh p).deriv]
  linarith only [hu p (interior_subset hp) q (interior_subset hq) hpq]

theorem derivative_bounds (hd : ∀ t, HasDerivAt f (g t) t)
    (hb : ∀ t ∈ Icc a A, g t ∈ Icc (-1) 0)
    (hp : p ∈ Icc a A) (hq : q ∈ Icc a A) (hpq : p ≤ q) :
    f q ≤ f p ∧ f p - f q ≤ 1*(q-p) := by
  have ha := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a A)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt) (fun t ht => (hb t (interior_subset ht)).2)
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a A)
    (fun t _ => ((hd t).fun_add (hasDerivAt_id' t)).continuousAt.continuousWithinAt)
    (fun t _ => ((hd t).fun_add (hasDerivAt_id' t)).hasDerivWithinAt)
    (fun t ht => by linarith only [(hb t (interior_subset ht)).1])
  exact ⟨ha hp hq hpq,by linarith only [hm hp hq hpq]⟩

end Sharp.Fixed.DirectCheck.Cutoff
