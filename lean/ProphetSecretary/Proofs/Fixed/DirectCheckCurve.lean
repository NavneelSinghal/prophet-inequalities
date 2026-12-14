module

public import ProphetSecretary.Proofs.Fixed.DirectCheckSteps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.DirectCheck
open Loss Rank
variable {l a x ρ σ : ℝ} {c : Cells}

def value (l a ρ x : ℝ) := correction l a ρ x + cplus * success ρ * x

/-- Curvature hypotheses at a corner, as stated in fix-num.tex:329–371. -/
structure Curve (l a : ℝ) : Prop where
  rate : 0 < l
  cutoff : 0 < a
  time : ∀ ρ ∈ Icc 0 l, ∀ x ∈ unit,
    ConvexOn ℝ unit (fun s => integrand l a ρ x s + 6*s^2/2)
  mark : ∀ ρ ∈ Icc 0 l, Upper 7 unit (value l a ρ)
  rank : ∀ x ∈ unit, Upper (1/12) (Icc 0 l) (fun ρ => value l a ρ x)

theorem time_int (h : Curve l a) (ρ x : ℝ) :
    IntervalIntegrable (integrand l a ρ x) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  have hu := Linear.U_cont h.rate h.cutoff
  have hv : ContinuousOn (affine l a).v unit :=
    fun s _ => (Linear.v_deriv h.rate a s).continuousAt.continuousWithinAt
  have hw : ContinuousOn (fun s => exp (-ρ*(1-s))) unit := by fun_prop
  exact hw.mul
    ((continuousOn_id.mul ((hu.sub continuousOn_const).sup continuousOn_const)).add
      ((continuousOn_const.sub continuousOn_id).mul ((hv.sub continuousOn_const).sup
        continuousOn_const)))

theorem lower_entry (c : Cells) (l a : ℝ) (hρ : 0 ≤ ρ) (hx : x ∈ unit) :
    lower l a c.D ρ ≤ value l a ρ x - c.D x := by
  obtain ⟨K,hK⟩ := step_bound c.steps
  apply ciInf_le (f:=fun v : unit => entry l a c.D ρ v) _ (⟨x,hx⟩ : unit)
  refine ⟨-K,?_⟩
  rintro _ ⟨v,rfl⟩
  have hp : 0 ≤ correction l a ρ v := by
    refine intervalIntegral.integral_nonneg zero_le_one fun s hs => ?_
    exact mul_nonneg (exp_pos _).le (add_nonneg (mul_nonneg hs.1 (le_max_right _ _))
      (mul_nonneg (sub_nonneg.mpr hs.2) (le_max_right _ _)))
  have hh : 0 ≤ success ρ := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hρ))
  have hk := (le_abs_self (c.D v)).trans (hK v v.2)
  change -K ≤ correction l a ρ v + cplus * success ρ * v.val - c.D v
  linarith only [hk,hp,mul_nonneg (mul_nonneg (show 0 ≤ cplus by unfold cplus; norm_num) hh) v.2.1]

theorem rank_upper (c : Cells) (h : Curve l a) :
    Upper (1/12) (Icc 0 l) (lower l a c.D) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro u hu v hv α β hα hβ he
  simp only [smul_eq_mul]
  apply le_sub_iff_add_le.mpr
  have : Nonempty unit := ⟨⟨0,le_rfl,zero_le_one⟩⟩
  refine le_ciInf fun y => ?_
  have hh := (h.rank y y.2).2 hu hv hα hβ he
  simp only [smul_eq_mul] at hh
  change _ ≤ value l a (α*u+β*v) y - c.D y
  linarith only [hh,mul_le_mul_of_nonneg_left (lower_entry c l a hu.1 y.2) hα,
    mul_le_mul_of_nonneg_left (lower_entry c l a hv.1 y.2) hβ,congrArg (· * c.D y) he]

theorem rank_int (c : Cells) (h : Curve l a) :
    IntervalIntegrable (lower l a c.D) volume 0 l := by
  let f := fun ρ => cplus * success ρ
  have hf : Continuous f := by unfold f success; fun_prop
  have ha : AntitoneOn (fun ρ => lower l a c.D ρ - f ρ) (uIcc 0 l) := by
    rw [uIcc_of_le h.rate.le]
    intro u hu v hv huv
    have : Nonempty unit := ⟨⟨0,le_rfl,zero_le_one⟩⟩
    refine le_sub_iff_add_le.mpr (le_ciInf fun y => ?_)
    have hm : f u ≤ f v := mul_le_mul_of_nonneg_left
      (sub_le_sub_left (exp_le_exp.mpr (neg_le_neg huv)) _) (by unfold cplus; norm_num)
    have hc : correction l a v y ≤ correction l a u y := by
      refine intervalIntegral.integral_mono_on zero_le_one (time_int h _ _) (time_int h _ _)
        fun s hs => ?_
      have h₁ := sub_nonneg.mpr hs.2
      exact mul_le_mul_of_nonneg_right
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg huv) h₁))
        (add_nonneg (mul_nonneg hs.1 (le_max_right _ _)) (mul_nonneg h₁ (le_max_right _ _)))
    have he := lower_entry c l a hv.1 y.2
    change lower l a c.D v - f v + f u ≤ correction l a u y + f u * y - c.D y
    change lower l a c.D v ≤ correction l a v y + f v * y - c.D y at he
    linarith only [he,hc,mul_le_of_le_one_right (sub_nonneg.mpr hm) y.2.2]
  simpa only [sub_add_cancel] using ha.intervalIntegrable.add (hf.intervalIntegrable 0 l)

end Sharp.Fixed.DirectCheck
