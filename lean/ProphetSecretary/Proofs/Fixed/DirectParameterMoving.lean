module

public import ProphetSecretary.Proofs.Fixed.DirectParameterSecant
public import ProphetSecretary.Proofs.Fixed.DirectMarkArea
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.DirectCheck
open Loss Rank
namespace Parameter
open intervalIntegral

variable {W b : ℝ → ℝ → ℝ} {M : Fn} {m K : ℝ} {S : Set ℝ}

/-- Secant form of the moving-limit estimate in fix-num.tex.
The untruncated contribution has curvature at most M(s). Truncation
at x costs at most K²/m, since the total crossing error is bounded by
the area of two triangles. No derivative at a crossing is needed. -/
theorem moving (x : ℝ) (hs : Convex ℝ S) (hm : 0 < m) (hk : 0 ≤ K)
    (hi : IntervalIntegrable M volume 0 1) (hn : ∀ s ∈ unit, 0 ≤ M s)
    (hf : ∀ t ∈ S, ContinuousOn (W t) unit)
    (hc : ∀ t ∈ S, Mark.Cross m (W t))
    (hw : ∀ t ∈ S, ContinuousOn (b t) unit)
    (hb : ∀ t ∈ S, ∀ s ∈ unit, b t s ∈ unit)
    (hd : ∀ p ∈ S, ∀ q ∈ S, p ≤ q → ∀ s ∈ unit,
      W q s ≤ W p s ∧ W p s - W q s ≤ K*(q-p))
    (hu : ∀ s ∈ unit, Upper (M s) S (fun t => b t s * (W t s - x))) :
    Upper ((∫ s in (0:ℝ)..1, M s) + K^2/m) S (fun t => Mark.area (b t) (W t) x) := by
  refine (upper_iff hs).mpr ?_
  intro p hp q hq hpq α β hα hβ he
  let r := α*p+β*q
  have hr : r ∈ S := hs hp hq hα hβ he
  let d := α*β*(q-p)^2/2
  have hd' : 0 ≤ d := by unfold d; positivity
  let e := fun s => α*Mark.part (b p) (W p) x s + β*Mark.part (b q) (W q) x s -
    Mark.part (b r) (W r) x s - M s * d
  have hi' (t : ℝ) (ht : t ∈ S) := Mark.part_int (hw t ht) (hf t ht) x
  have hi₀ := (((hi' p hp).const_mul α).add ((hi' q hq).const_mul β)).sub (hi' r hr)
  have he' : IntervalIntegrable e volume 0 1 := hi₀.sub (hi.mul_const d)
  have hc' : Mark.Cross m (fun s => W p s - x) := by
    intro s h₁ t h₂ hst
    simpa only [sub_sub_sub_cancel_right] using hc p hp s h₁ t h₂ hst
  have ht := Mark.tent hm ((hf p hp).sub continuousOn_const) hc' hα hβ he
    (mul_nonneg hk (sub_nonneg.mpr hpq)) he' (by
      intro s hs'
      have hs₀ := hd p hp q hq hpq s hs'
      exact crossing_error hα hβ (hb p hp s hs') (hb q hq s hs') (hb r hr s hs').1
        (sub_le_sub hs₀.1 le_rfl)
        (by rw [sub_sub_sub_cancel_right]; exact hs₀.2)
        (mul_nonneg (hn s hs') hd')
        ((upper_iff hs).mp (hu s hs') p hp q hq hpq α β hα hβ he))
  unfold e at ht
  rw [integral_sub hi₀ (hi.mul_const d),intervalIntegral.integral_mul_const,
    integral_sub (((hi' p hp).const_mul α).add ((hi' q hq).const_mul β)) (hi' r hr),
    integral_add ((hi' p hp).const_mul α) ((hi' q hq).const_mul β),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at ht
  unfold Mark.area
  rw [add_mul]
  apply sub_le_iff_le_add'.mp
  refine ht.trans_eq ?_
  field_simp

end Parameter
end Sharp.Fixed.DirectCheck
