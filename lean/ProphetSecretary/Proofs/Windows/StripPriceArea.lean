module

public import ProphetSecretary.Proofs.Windows.GridIntegrable
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring

/-! Computing the strip price from the areas under H and ℓ. -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace Sharp.Windows.Strip

def A (a : Test) (x : ℝ) := ∫ r in (0:ℝ)..x, a.p.H r

def B (a : Test) (x : ℝ) := ∫ r in (0:ℝ)..x, a.p.ℓ r

variable {a : Test} {t v l u x k m : ℝ} {f : Fn}

theorem price_zero (a : Test) (v : ℝ) : Grid.J a 0 v = v * a.p.ℓ 0 := by
  simp [Grid.J, Weights.Z, Weights.H, intervalIntegral.integral_const, smul_eq_mul]

private lemma int_from_zero (hc : ContinuousOn f unit) (hx : x ∈ unit) :
    IntervalIntegrable f volume 0 x :=
  (hc.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1

theorem price_pos (ha : a.valid) (ht : 0 < t) (ht' : t ≤ 1) (hv : v ∈ unit) :
    Grid.J a t v =
      ((A a t - A a (t*(1-v))) + (B a t - B a (t*(1-v)))) / t := by
  have hp := (Grid.Valid.mk ha).hp
  have hH := Single.H_cont hp
  have hℓ : ContinuousOn a.p.ℓ unit := hp.2.2.2.2.2.2.1.1
  have ht₁ : t ∈ unit := ⟨ht.le, ht'⟩
  have ht₀ := Grid.mul_unit ht₁ (Grid.one_sub hv)
  have hi {f : Fn} (hc : ContinuousOn f unit) :
      IntervalIntegrable f volume (t*(1-v)) t :=
    (int_from_zero hc ht₀).symm.trans (int_from_zero hc ht₁)
  rw [Grid.J, intervalIntegral.integral_comp_mul_left a.p.Z ht.ne', mul_one, smul_eq_mul,
    inv_mul_eq_div, A, A, B, B,
    intervalIntegral.integral_interval_sub_left (int_from_zero hH ht₁) (int_from_zero hH ht₀),
    intervalIntegral.integral_interval_sub_left (int_from_zero hℓ ht₁) (int_from_zero hℓ ht₀),
    ← intervalIntegral.integral_add (hi hH) (hi hℓ)]
  rfl

/-- The trapezoid stops at x, which can be anywhere in the affine interval. -/
theorem partial_trapezoid (hc : ContinuousOn f unit) (hl : 0 ≤ l) (hu : u ≤ 1)
    (hx : x ∈ Icc l u) (hf : ∀ r ∈ Icc l u, f r = k + m*r) :
    (∫ r in (0:ℝ)..x, f r) - (∫ r in (0:ℝ)..l, f r) =
      (x-l) * (f l + f x) / 2 := by
  have hx' := hx.2.trans hu
  rw [intervalIntegral.integral_interval_sub_left (int_from_zero hc ⟨hl.trans hx.1, hx'⟩)
    (int_from_zero hc ⟨hl, hx.1.trans hx'⟩)]
  have he : EqOn f (fun r => k + m*r) (uIcc l x) := by
    rw [uIcc_of_le hx.1]
    exact fun r hr => hf r ⟨hr.1, hr.2.trans hx.2⟩
  rw [intervalIntegral.integral_congr he, hf l ⟨le_rfl, hx.1.trans hx.2⟩, hf x hx,
    intervalIntegral.integral_add intervalIntegrable_const
      ((continuous_id'.intervalIntegrable _ _).const_mul m),
    intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem A_cell (ha : a.valid) (hl : 0 ≤ l) (hu : u ≤ 1) (hx : x ∈ Icc l u)
    (hf : ∀ r ∈ Icc l u, a.p.H r = k + m*r) :
    A a x - A a l = (x-l) * (a.p.H l + a.p.H x) / 2 :=
  partial_trapezoid (Single.H_cont (Grid.Valid.mk ha).hp) hl hu hx hf

theorem B_cell (ha : a.valid) (hl : 0 ≤ l) (hu : u ≤ 1) (hx : x ∈ Icc l u)
    (hf : ∀ r ∈ Icc l u, a.p.ℓ r = k + m*r) :
    B a x - B a l = (x-l) * (a.p.ℓ l + a.p.ℓ x) / 2 :=
  partial_trapezoid (Grid.Valid.mk ha).hp.2.2.2.2.2.2.1.1 hl hu hx hf

end Sharp.Windows.Strip
