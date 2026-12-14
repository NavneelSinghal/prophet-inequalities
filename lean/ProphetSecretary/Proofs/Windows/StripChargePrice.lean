module

public import ProphetSecretary.Proofs.Windows.StripVertical
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quadratic price controls on a probability strip. A lower bound m on
the slope of Z gives an upper supporting parabola for the price at time t.
Its curvature is −m·t, so replacing t by the bottom time of the rectangle
is safe when m is nonnegative. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace Sharp.Windows.StripDP

variable {a : Test} {l h x y m t b u : ℝ}

/-- The checked lower bound on slopes may hold only on the part of the
profile visited by the strip. This difference form also works at knots. -/
def Slope (Z : Fn) (m l h : ℝ) :=
  ∀ x ∈ Icc l h, ∀ y ∈ Icc l h, x ≤ y → m*(y-x) ≤ Z y - Z x

theorem Slope.mono {Z : Fn} {l' h' : ℝ} (hs : Slope Z m l h)
    (hl : l ≤ l') (hh : h' ≤ h) : Slope Z m l' h' :=
  fun x hx y hy => hs x (Icc_subset_Icc hl hh hx) y (Icc_subset_Icc hl hh hy)

private theorem tangent_integral (c d x y : ℝ) :
    (∫ w in (1-x)..(1-y), c+d*(w-(1-y))) =
      c*(x-y)-d*(x-y)^2/2 := by
  have hi : Continuous (fun w : ℝ => d*(w-(1-y))) :=
    continuous_const.mul (continuous_id'.sub continuous_const)
  rw [intervalIntegral.integral_add intervalIntegrable_const (hi.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _) intervalIntegrable_const,
    integral_id,intervalIntegral.integral_const,intervalIntegral.integral_const,
    smul_eq_mul,smul_eq_mul]
  ring

theorem supporting_price (ha : a.valid) (ht : t ∈ unit)
    (hl : 0 ≤ l) (hh : h ≤ 1) (hx : x ∈ Icc l h) (hy : y ∈ Icc l h)
    (hs : Slope a.p.Z m (t*(1-h)) (t*(1-l))) :
    Grid.J a t x ≤ Grid.J a t y + a.p.Z (t*(1-y))*(x-y)-m*t*(x-y)^2/2 := by
  have H : Grid.Valid a := ⟨ha⟩
  let f (z : ℝ) := a.p.Z (t*z)
  let g (z : ℝ) := a.p.Z (t*(1-y))+m*t*(z-(1-y))
  have hg : Continuous g := continuous_const.add
    (continuous_const.mul (continuous_id'.sub continuous_const))
  have hu : Icc l h ⊆ unit := Icc_subset_Icc hl hh
  have hi {z : ℝ} (hz : z ∈ Icc l h) : IntervalIntegrable f volume (1-z) 1 := by
    refine ((H.Z_mul ht).mono ?_).intervalIntegrable
    rw [uIcc_of_le (sub_le_self _ (hu hz).1)]
    exact Icc_subset_Icc (sub_nonneg.mpr (hu hz).2) le_rfl
  have hp {z : ℝ} (hz : z ∈ Icc (1-h) (1-l)) :
      t*z ∈ Icc (t*(1-h)) (t*(1-l)) :=
    ⟨mul_le_mul_of_nonneg_left hz.1 ht.1,mul_le_mul_of_nonneg_left hz.2 ht.1⟩
  have hxy : 1-y ∈ Icc (1-h) (1-l) :=
    ⟨sub_le_sub_left hy.2 _,sub_le_sub_left hy.1 _⟩
  have hintegral : (∫ z in (1-x)..(1-y), f z) ≤ ∫ z in (1-x)..(1-y), g z := by
    rcases le_total (1-x) (1-y) with h|h
    · refine intervalIntegral.integral_mono_on h ((hi hx).trans (hi hy).symm)
        (hg.intervalIntegrable _ _) ?_
      intro z hz
      have hs' := hs _ (hp ⟨(sub_le_sub_left hx.2 _).trans hz.1,hz.2.trans hxy.2⟩)
        _ (hp hxy) (mul_le_mul_of_nonneg_left hz.2 ht.1)
      unfold f g
      linarith only [hs']
    · rw [intervalIntegral.integral_symm,intervalIntegral.integral_symm (f := g),neg_le_neg_iff]
      refine intervalIntegral.integral_mono_on h (hg.intervalIntegrable _ _)
        ((hi hy).trans (hi hx).symm) ?_
      intro z hz
      have hs' := hs _ (hp hxy)
        _ (hp ⟨hxy.1.trans hz.1,hz.2.trans (sub_le_sub_left hx.1 _)⟩)
        (mul_le_mul_of_nonneg_left hz.1 ht.1)
      unfold f g
      linarith only [hs']
  unfold g at hintegral
  rw [tangent_integral] at hintegral
  have he := intervalIntegral.integral_add_adjacent_intervals
    ((hi hx).trans (hi hy).symm) (hi hy)
  unfold Grid.J
  unfold f at he hintegral
  linarith only [he,hintegral]

theorem price_quad (ha : a.valid) (ht : t ∈ unit)
    (hl : 0 ≤ l) (hh : h ≤ 1) (hlh : l ≤ h) (hu : u ∈ Icc (0:ℝ) 1)
    (hm : 0 ≤ m) (hb : b ≤ t) (hs : Slope a.p.Z m (t*(1-h)) (t*(1-l))) :
    quad u (Grid.J a t l) ((Grid.J a t l+Grid.J a t h)/2+m*b*(h-l)^2/4)
      (Grid.J a t h) ≤ Grid.J a t (line u l h) := by
  have hy : line u l h ∈ Icc l h := by
    unfold line
    constructor
    · linarith only [mul_nonneg hu.1 (sub_nonneg.mpr hlh)]
    · linarith only [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hlh)]
  have h₀ := supporting_price ha ht hl hh (left_mem_Icc.mpr hlh) hy hs
  have h₁ := supporting_price ha ht hl hh (right_mem_Icc.mpr hlh) hy hs
  have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hm)
    (mul_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2)) (sq_nonneg (h-l)))
  have he := add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hu.2))
    (mul_le_mul_of_nonneg_left h₁ hu.1)
  unfold quad line
  unfold line at he
  linarith only [he,hc]

end Sharp.Windows.StripDP
