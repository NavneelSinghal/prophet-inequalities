module

public import ProphetSecretary.Proofs.Windows.BaselineReciprocal
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The inverse of the window profile is concave. The derivative of each
individual score is the reciprocal of its increasing survival factor.
Thus its positive excess is convex, and summing the excesses proves the claim. -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace Sharp.Windows.StripChord
open Profile Length Percentile
variable {n : ℕ} {A : System n} {u v x y t : ℝ}

theorem score_concave (ha : A.base) (i : Fin n) : ConcaveOn ℝ unit (A.x i) := by
  have hc : Continuous (primitive A i) := intervalIntegral.continuous_primitive
    ((regular ha).bound.others_cont i).intervalIntegrable _
  have hx : ContinuousOn (A.x i) unit := (hc.comp_continuousOn (time_cont ha)).div_const _
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc ..) hx ?_ ?_ <;> rw [interior_Icc]
  · exact fun y hy => (x_deriv ha i hy).differentiableAt.differentiableWithinAt
  intro x hx y hy hxy
  rw [(x_deriv ha i hx).deriv,(x_deriv ha i hy).deriv]
  have hx' := Ioo_subset_Icc_self hx
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (Bpos ha i (time_nonneg ha hx'))
    ((regular ha).bound.B_mono i (time_mono ha hx' (Ioo_subset_Icc_self hy) hxy))

private theorem excess_convex (ha : A.base) (i : Fin n) :
    ConvexOn ℝ unit (fun z => excess A z i) := by
  let f := fun z u => pos (A.Q i u - A.x i z)
  have hi (z) (hz : z ∈ unit) : Integrable (f z) uniform := by
    refine Integrable.of_bound (((Key.meas_score A ha.2.1 i).sub
      measurable_const).max measurable_const).aestronglyMeasurable 1 ?_
    refine .of_forall fun u => ?_
    have hu := (Key.score_unit A ha.2.1 i u).2
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le ((sub_le_self _ (hz.1.trans (x_lower ha i hz))).trans hu) zero_le_one
  refine ⟨convex_Icc ..,?_⟩
  intro x hx y hy a b ha' hb hab
  have hz : a • x + b • y ∈ unit := (convex_Icc ..) hx hy ha' hb hab
  have hp := (score_concave ha i).2 hx hy ha' hb hab
  have h := integral_mono (hi _ hz) (((hi x hx).const_mul a).add ((hi y hy).const_mul b))
  simp only [Pi.add_apply,integral_add ((hi x hx).const_mul a) ((hi y hy).const_mul b),
    integral_const_mul] at h
  simp only [smul_eq_mul] at hp ⊢
  apply h
  intro u
  dsimp [f,pos]
  refine max_le ?_ (add_nonneg (mul_nonneg ha' (le_max_right _ _))
    (mul_nonneg hb (le_max_right _ _)))
  exact le_trans (by linarith only [hp,congrArg (· * A.Q i u) hab] :
    A.Q i u - A.x i (a*x+b*y) ≤ a*(A.Q i u - A.x i x) + b*(A.Q i u - A.x i y))
    (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha')
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))

theorem reciprocal_concave (ha : A.base) :
    ConcaveOn ℝ unit (fun x => 1 / A.F x) := by
  refine ⟨convex_Icc ..,?_⟩
  intro x hx y hy a b ha' hb hab
  have hz : a • x + b • y ∈ unit := (convex_Icc ..) hx hy ha' hb hab
  have he := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => (excess_convex ha i).2 hx hy ha' hb hab)
  rw [Finset.sum_add_distrib,← Finset.smul_sum,← Finset.smul_sum] at he
  dsimp only
  rw [reciprocal ha hx,reciprocal ha hy,reciprocal ha hz]
  change a • (1/A.g - ∑ i, excess A x i) + b • (1/A.g - ∑ i, excess A y i) ≤
    1/A.g - ∑ i, excess A (a • x + b • y) i
  simp only [smul_eq_mul] at he ⊢
  linarith only [he,congrArg (· * (1/A.g)) hab]

def chord (u v t : ℝ) := u*v / ((1-t)*v + t*u)

theorem den_pos (hu : 0 < u) (hv : 0 < v) (ht : t ∈ unit) :
    0 < (1-t)*v+t*u := by
  rcases ht.1.eq_or_lt with h|h
  · simpa [← h] using hv
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hv.le) (mul_pos h hu)

theorem F_pos (ha : A.base) (hx : x ∈ unit) : 0 < A.F x :=
  ha.2.2.1.1.trans_le (F_lower ha hx)

theorem chord_upper (ha : A.base) (hx : x ∈ unit) (hy : y ∈ unit)
    (hu : A.F x ≤ u) (hv : A.F y ≤ v) (ht : t ∈ unit) :
    A.F ((1-t)*x + t*y) ≤ chord u v t := by
  have h₁ := F_pos ha hx
  have h₂ := F_pos ha hy
  have h₃ := h₁.trans_le hu
  have h₄ := h₂.trans_le hv
  have he := (reciprocal_concave ha).2 hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hz : (1-t)*x+t*y ∈ unit :=
    (convex_Icc ..) hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have h₅ := F_pos ha hz
  have hh : (1-t)*(1/u) + t*(1/v) ≤ 1/A.F ((1-t)*x+t*y) :=
    le_trans (add_le_add
      (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le h₁ hu) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le h₂ hv) ht.1)) he
  rw [chord,le_div_iff₀ (den_pos h₃ h₄ ht)]
  field_simp at hh
  linarith only [hh]

end Sharp.Windows.StripChord
