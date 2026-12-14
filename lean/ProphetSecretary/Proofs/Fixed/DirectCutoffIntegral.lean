module

public import ProphetSecretary.Proofs.Fixed.DirectCutoffDerivative
public import ProphetSecretary.Proofs.Fixed.DirectRateProduct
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


/-! Each moving endpoint costs the inverse slope of its threshold.
The pending weight cancels the 1/s bound of fix-num.tex 380–409. -/

def weight (ρ s : ℝ) := exp (-ρ*(1-s))
def before (ρ s : ℝ) := weight ρ s * s
def after (ρ s : ℝ) := weight ρ s * (1-s)

private theorem weight_mem (hρ : 0 ≤ ρ) (hs : s ∈ unit) : weight ρ s ∈ unit :=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hρ) (sub_nonneg.mpr hs.2))⟩

private theorem before_cont (ρ : ℝ) : ContinuousOn (before ρ) unit := by
  unfold before weight
  fun_prop

private theorem after_cont (ρ : ℝ) : ContinuousOn (after ρ) unit := by
  unfold after weight
  fun_prop

private theorem pending_point (hl : 0 < l) (hρ : 0 ≤ ρ) (hs : s ∈ unit) (x : ℝ) :
    Upper 1 (Icc a A) (fun b => before ρ s * ((affine l b).U s - x)) := by
  refine upper_deriv (g:=fun t => before ρ s * (-speed l s t - 0))
    (fun t => ((pending_deriv hl s t).sub (hasDerivAt_const t x)).const_mul _) ?_
  intro p hp q hq hpq
  have hw := weight_mem hρ hs
  have he := mul_le_mul_of_nonneg_left (speed_diff hl hs.1 hpq) hw.1
  unfold before
  linarith only [he,mul_le_of_le_one_left (sub_nonneg.mpr hpq) hw.2]

private theorem spent_point (hl : 0 < l) (hρ : 0 ≤ ρ) (hs : s ∈ unit) (x : ℝ) :
    Upper 0 (Icc a A) (fun b => after ρ s * (spentExt l b s - x)) := by
  refine upper_deriv (g:=fun t => after ρ s * (-exp (-l*pos (s-t)) - 0))
    (fun t => ((spentExt_cutoff hl t s).sub (hasDerivAt_const t x)).const_mul _) ?_
  intro p hp q hq hpq
  rw [zero_mul,sub_nonpos]
  refine mul_le_mul_of_nonneg_left (sub_le_sub (neg_le_neg (exp_le_exp.mpr ?_)) le_rfl)
    (mul_nonneg (weight_mem hρ hs).1 (sub_nonneg.mpr hs.2))
  exact mul_le_mul_of_nonpos_left (max_le_max (sub_le_sub_left hpq _) le_rfl)
    (neg_nonpos.mpr hl.le)

private theorem pending (hl : l ∈ Ioc (0:ℝ) 0.65) (ha : Icc a A ⊆ Ioo (0:ℝ) 1)
    (hρ : 0 ≤ ρ) (x : ℝ) :
    Upper 5 (Icc a A) (fun t => Mark.area (before ρ) (affine l t).U x) := by
  rw [show (5:ℝ) = (∫ _s in (0:ℝ)..1, (1:ℝ)) + 1^2/(1/4) by norm_num]
  refine moving (W:=fun t => (affine l t).U) (b:=fun _ => before ρ) (M:=fun _ => 1)
    x (convex_Icc _ _) (by norm_num) zero_le_one intervalIntegrable_const
    (fun _ _ => zero_le_one) (fun _ ht => Linear.U_cont hl.1 (ha ht).1)
    (fun _ ht => pending_cross hl.1 hl.2 (ha ht)) (fun _ _ => before_cont _) ?_ ?_
    (fun _ hs => pending_point hl.1 hρ hs x)
  · intro _ _ s hs
    have hw := weight_mem hρ hs
    exact ⟨mul_nonneg hw.1 hs.1,(mul_le_of_le_one_left hs.1 hw.2).trans hs.2⟩
  · intro p hp q hq hpq s hs
    apply derivative_bounds (pending_deriv hl.1 s) _ hp hq hpq
    intro t ht
    have hh := speed_mem hl.1 hs.1 (ha ht).1
    exact ⟨neg_le_neg hh.2,neg_nonpos.mpr hh.1⟩

private theorem spent (hl : l ∈ Ioc (0:ℝ) 0.65) (ha : Icc a A ⊆ Ioo (0:ℝ) 1)
    (hρ : 0 ≤ ρ) (x : ℝ) :
    Upper 3 (Icc a A) (fun t => Mark.area (after ρ) (spentExt l t) x) := by
  rw [show (3:ℝ) = (∫ _s in (0:ℝ)..1, (0:ℝ)) + 1^2/(1/3) by norm_num]
  refine moving (W:=spentExt l) (b:=fun _ => after ρ) (M:=fun _ => 0)
    x (convex_Icc _ _) (by norm_num) zero_le_one intervalIntegrable_const
    (fun _ _ => le_rfl) (fun _ _ => spentExt_cont hl.1 _)
    (fun _ ht => spentExt_cross hl.1 hl.2 (ha ht).1) (fun _ _ => after_cont _) ?_ ?_
    (fun _ hs => spent_point hl.1 hρ hs x)
  · intro _ _ s hs
    have hw := weight_mem hρ hs
    exact ⟨mul_nonneg hw.1 (sub_nonneg.mpr hs.2),
      (mul_le_of_le_one_left (sub_nonneg.mpr hs.2) hw.2).trans (sub_le_self _ hs.1)⟩
  · intro p hp q hq hpq s _
    refine derivative_bounds (g:=fun t => -exp (-l*pos (s-t))) (fun t =>
      spentExt_cutoff hl.1 t s) ?_ hp hq hpq
    exact fun _ _ => ⟨neg_le_neg (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hl.1.le) (le_max_right _ _))),neg_nonpos.mpr (exp_pos _).le⟩

theorem integral (hl : l ∈ Ioc (0:ℝ) 0.65) (ha : Icc a A ⊆ Ioo (0:ℝ) 1)
    (hρ : 0 ≤ ρ) (hx : 0 ≤ x) :
    Upper 8 (Icc a A) (fun t => correction l t ρ x) := by
  have hh : Upper 8 (Icc a A) (fun t =>
      Mark.area (before ρ) (affine l t).U x + Mark.area (after ρ) (spentExt l t) x) := by
    rw [show (8:ℝ) = 5+3 by norm_num]
    exact upper_add (pending hl ha hρ x) (spent hl ha hρ x)
  refine ConcaveOn.congr hh ?_
  intro t ht
  apply congrArg (· - 8*t^2/2)
  dsimp only [Mark.area,correction]
  rw [← intervalIntegral.integral_add
    (Mark.part_int (before_cont _) (Linear.U_cont hl.1 (ha ht).1) x)
    (Mark.part_int (after_cont _) (spentExt_cont hl.1 _) x)]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [Mark.part,before,after,weight,spentExt_pos hl.1 t s hx]
  ring

end Sharp.Fixed.DirectCheck.Cutoff
