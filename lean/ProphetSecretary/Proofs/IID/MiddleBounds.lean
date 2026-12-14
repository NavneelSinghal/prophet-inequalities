module

public import ProphetSecretary.Companion
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The three anchor evaluations and the curvature check in iid/lower-bound.tex.
The left and right secants separately bound the slope after subtracting the
lower quadratic. This avoids any need for an upper bound on the curvature. -/

@[expose] public section
noncomputable section
open Real Set
namespace Sharp.IID.Middle

/-- Scalar inequalities from the exterior cells, curvature cells and anchor
evaluations. The second derivative need only be bounded on the open interval. -/
structure Bounds (H : ℝ → ℝ) : Prop where
  exterior : ∀ x ∈ Icc (0.30:ℝ) 0.405 ∪ Icc 0.410 0.55, x / 10^8 < H x
  curvature : ContinuousOn H (Icc 0.405 0.410) ∧ ∃ D E : ℝ → ℝ,
    ∀ x ∈ Ioo (0.405:ℝ) 0.410, HasDerivAt H (D x) x ∧ HasDerivAt D (E x) x ∧
      0.00799 ≤ E x
  left : 10^36 * H (anchorRate - 1/10^16) ≤ 196966
  center : 196793 ≤ 10^36 * H anchorRate
  right : 10^36 * H (anchorRate + 1/10^16) ≤ 196969

variable {H : ℝ → ℝ}

private theorem tangent {f : ℝ → ℝ} {S : Set ℝ} (hc : ConvexOn ℝ S f)
    {a x d : ℝ} (ha : a ∈ S) (hx : x ∈ S) (hd : HasDerivAt f d a) :
    f a + d * (x-a) ≤ f x := by
  rcases lt_trichotomy a x with h|h|h
  · have hs := hc.le_slope_of_hasDerivAt ha hx h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
    linarith only [hs]
  · simp [h]
  · have hs := hc.slope_le_of_hasDerivAt hx ha h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
    linarith only [hs]

theorem Bounds.quadratic (h : Bounds H) :
    ∃ d : ℝ, |d| ≤ 1.4 / 10^18 ∧ ∀ x ∈ Icc (0.405:ℝ) 0.410,
      H anchorRate + d * (x-anchorRate) + 0.00799/2 * (x-anchorRate)^2 ≤ H x := by
  obtain ⟨hc, D, E, hd⟩ := h.curvature
  let f := fun x => H x - 0.00799/2 * (x-anchorRate)^2
  let g := fun x => D x - 0.00799 * (x-anchorRate)
  have hf (x) (hx : x ∈ Ioo (0.405:ℝ) 0.410) : HasDerivAt f (g x) x := by
    have hu := ((hasDerivAt_id' x).sub_const anchorRate).pow 2
    convert (hd x hx).1.fun_sub (hu.const_mul (0.00799 / 2)) using 1
    dsimp [g]
    ring
  have hg (x) (hx : x ∈ Ioo (0.405:ℝ) 0.410) : HasDerivAt g (E x - 0.00799) x := by
    simpa [g] using (hd x hx).2.1.fun_sub
      (((hasDerivAt_id' x).sub_const anchorRate).const_mul 0.00799)
  have cv : ConvexOn ℝ (Icc 0.405 0.410) f := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := g) (f'' := fun x => E x - 0.00799)
      (convex_Icc ..) (hc.sub (continuousOn_const.mul
        ((continuousOn_id.sub continuousOn_const).pow 2))) ?_ ?_ ?_ <;> rw [interior_Icc]
    · exact fun x hx => (hf x hx).hasDerivWithinAt
    · exact fun x hx => (hg x hx).hasDerivWithinAt
    · exact fun x hx => sub_nonneg.mpr (hd x hx).2.2
  have ha : anchorRate ∈ Ioo (0.405:ℝ) 0.410 := by norm_num [anchorRate]
  have hq (x) (hx : x ∈ Icc (0.405:ℝ) 0.410) :
      H anchorRate + g anchorRate * (x-anchorRate) + 0.00799/2 * (x-anchorRate)^2 ≤ H x := by
    have hh := tangent cv (Ioo_subset_Icc_self ha) hx (hf anchorRate ha)
    simpa [f, ← le_sub_iff_add_le] using hh
  refine ⟨g anchorRate, abs_le.mpr ⟨?_, ?_⟩, hq⟩
  · have hl := hq (anchorRate - 1/10^16) (by norm_num [anchorRate])
    linarith only [hl, h.left, h.center]
  · have hr := hq (anchorRate + 1/10^16) (by norm_num [anchorRate])
    linarith only [hr, h.right, h.center]

theorem Bounds.central (h : Bounds H) {x : ℝ} (hx : x ∈ Icc (0.405:ℝ) 0.410) :
    0 < H x ∧ (1/10^13 ≤ |x-anchorRate| → 3.97/10^29 < H x) := by
  obtain ⟨d,hd,hq⟩ := h.quadratic
  have hp : -(1.4/10^18) * |x-anchorRate| ≤ d * (x-anchorRate) := by
    rw [neg_mul]
    have hw := mul_le_mul_of_nonneg_right hd (abs_nonneg (x-anchorRate))
    rw [← abs_mul] at hw
    exact (abs_le.mp hw).1
  have hl := hq x hx
  rw [← sq_abs (x-anchorRate)] at hl
  constructor
  · linarith only [h.center, hp, hl, sq_nonneg (|x-anchorRate| - 2/10^16),
      sq_nonneg |x-anchorRate|]
  · intro hz
    linarith only [h.center, hp, hl, hz, sq_nonneg (|x-anchorRate| - 1/10^13)]

theorem Bounds.surplus (h : Bounds H) {x : ℝ} (hx : x ∈ Icc (0.30:ℝ) 0.55) :
    0 < H x ∧ (1/10^13 ≤ |x-anchorRate| → (upper-lower)*x < H x) := by
  by_cases hc : x ∈ Icc (0.405:ℝ) 0.410
  · refine ⟨(h.central hc).1, fun hz => ?_⟩
    unfold upper lower
    linarith only [(h.central hc).2 hz, hc.2]
  · have ho : x ∈ Icc (0.30:ℝ) 0.405 ∪ Icc 0.410 0.55 := by
      by_cases hl : x ≤ 0.405
      · exact Or.inl ⟨hx.1,hl⟩
      · exact Or.inr ⟨le_of_not_ge (fun hu => hc ⟨le_of_not_ge hl,hu⟩),hx.2⟩
    refine ⟨by linarith only [h.exterior x ho, hx.1], fun _ => ?_⟩
    unfold upper lower
    linarith only [h.exterior x ho, hx.1]

end Sharp.IID.Middle
