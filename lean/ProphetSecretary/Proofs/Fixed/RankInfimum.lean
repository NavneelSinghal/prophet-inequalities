module

public import ProphetSecretary.Proofs.Fixed.RankCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.Rank
open Loss
variable {F : Reduction} {φ : Fn} {z t : ℝ}
variable {D : Fn} {ρ σ y : ℝ}

/-- The values at cuts are unrestricted by the interpolation condition.
Record separately whether the point is to the left of, equal to or to
the right of each cut. -/
theorem step_bound (hD : Windows.steps D) : ∃ K : ℝ, ∀ y ∈ unit, ‖D y‖ ≤ K := by
  obtain ⟨A,hA⟩ := hD.1
  let code (y : unit) (d : A) := (decide (d.val < y.val), decide (y.val < d.val))
  have hs {u v : unit} (he : code u = code v) (hu : u.val < v.val) :
      D u = D v := by
    have hc (d : ℝ) (hd : d ∈ A) : d ∉ Icc u.val v.val := by
      intro hh
      have h₀ := congrFun he ⟨d,hd⟩
      simp only [code,Prod.mk.injEq,decide_eq_decide] at h₀
      rcases hh.1.eq_or_lt with h'|h'
      · exact hh.1.not_gt (h₀.1.mpr (h' ▸ hu))
      · exact hh.2.not_gt (h₀.2.mp h')
    simpa using (hA u u.2 v v.2 hu hc 1 ⟨zero_le_one,le_rfl⟩).symm
  let f (b : A → Bool × Bool) := ‖D (Function.invFun code b).val‖
  obtain ⟨K,hK⟩ := (Set.finite_range f).bddAbove
  refine ⟨K,fun y hy => ?_⟩
  let u : unit := ⟨y,hy⟩
  let v := Function.invFun code (code u)
  have he : code v = code u := Function.apply_invFun_apply
  have hh : D v = D u := by
    rcases lt_trichotomy v.val u.val with h|h|h
    · exact hs he h
    · rw [h]
    · exact (hs he.symm h).symm
  change ‖D u‖ ≤ K
  rw [← hh]
  exact hK (mem_range_self (f:=f) (code u))

def integrand (l a ρ y s : ℝ) :=
  exp (-ρ*(1-s)) * (s * pos ((affine l a).U s - y) +
    (1-s) * pos ((affine l a).v s - y))

theorem correction_int (h : F.base) (ρ y : ℝ) :
    IntervalIntegrable (integrand F.l F.a ρ y) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  have hu := Linear.U_cont (Gain.l_pos h) (Gain.a_mem h).1
  have hv : ContinuousOn (affine F.l F.a).v unit :=
    fun s _ => (Linear.v_deriv (Gain.l_pos h) F.a s).continuousAt.continuousWithinAt
  have hw : ContinuousOn (fun s => exp (-ρ*(1-s))) unit := by fun_prop
  exact hw.mul
    ((continuousOn_id.mul ((hu.sub continuousOn_const).sup continuousOn_const)).add
      ((continuousOn_const.sub continuousOn_id).mul ((hv.sub continuousOn_const).sup
        continuousOn_const)))

theorem correction_anti (h : F.base) (y : ℝ) (hρ : ρ ≤ σ) :
    correction F.l F.a σ y ≤ correction F.l F.a ρ y := by
  refine intervalIntegral.integral_mono_on zero_le_one (correction_int h σ y)
    (correction_int h ρ y) fun s hs => ?_
  have h₁ := sub_nonneg.mpr hs.2
  exact mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hρ) h₁))
    (add_nonneg (mul_nonneg hs.1 (le_max_right _ _)) (mul_nonneg h₁ (le_max_right _ _)))

theorem lower_le (F : Reduction) (hD : Windows.steps D) (hρ : 0 ≤ ρ) (hy : y ∈ unit) :
    lower F.l F.a D ρ ≤ entry F.l F.a D ρ y := by
  obtain ⟨K,hK⟩ := step_bound hD
  apply ciInf_le (f:=fun v : unit => entry F.l F.a D ρ v) _ (⟨y,hy⟩ : unit)
  refine ⟨-K,?_⟩
  rintro _ ⟨v,rfl⟩
  have hp : 0 ≤ correction F.l F.a ρ v := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro s hs
    have hh := sub_nonneg.mpr hs.2
    exact mul_nonneg (exp_pos _).le
      (add_nonneg (mul_nonneg hs.1 (le_max_right _ _)) (mul_nonneg hh (le_max_right _ _)))
  have hh : 0 ≤ success ρ := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hρ))
  have hk := (le_abs_self (D v)).trans (hK v v.2)
  change -K ≤ correction F.l F.a ρ v + cplus * success ρ * v.val - D v
  linarith only [hk,hp,mul_nonneg (mul_nonneg (show 0 ≤ cplus by unfold cplus; norm_num) hh) v.2.1]

/-- After subtracting the increasing term c₊(1−exp(−ρ)), the envelope
is decreasing in rank, even if D has jumps. -/
theorem lower_int (h : F.base) (hD : Windows.steps D) :
    IntervalIntegrable (lower F.l F.a D) volume 0 F.l := by
  let f := fun ρ => cplus * success ρ
  have hf : Continuous f := by unfold f success; fun_prop
  have ha : AntitoneOn (fun ρ => lower F.l F.a D ρ - f ρ) (uIcc 0 F.l) := by
    rw [uIcc_of_le (Gain.l_pos h).le]
    intro ρ hρ σ hσ hh
    refine le_sub_iff_add_le.mpr ?_
    unfold lower
    have : Nonempty unit := ⟨⟨0,le_rfl,zero_le_one⟩⟩
    refine le_ciInf fun v => ?_
    have hm : f ρ ≤ f σ := mul_le_mul_of_nonneg_left
      (sub_le_sub_left (exp_le_exp.mpr (neg_le_neg hh)) _) (by unfold cplus; norm_num)
    have hb := mul_le_of_le_one_right (sub_nonneg.mpr hm) v.2.2
    have he := lower_le F hD hσ.1 v.2
    change lower F.l F.a D σ - f σ + f ρ ≤ correction F.l F.a ρ v + f ρ * v - D v
    change lower F.l F.a D σ ≤ correction F.l F.a σ v + f σ * v - D v at he
    linarith only [he,hb,correction_anti h v hh]
  simpa only [sub_add_cancel] using ha.intervalIntegrable.add (hf.intervalIntegrable 0 F.l)

end Sharp.Fixed.Rank
