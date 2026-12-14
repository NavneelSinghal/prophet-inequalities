module

public import ProphetSecretary.Proofs.Prices.ChordDensity
public import ProphetSecretary.Proofs.Prices.ChordIntegral
public import ProphetSecretary.Proofs.Prices.ChordTotals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integrate over two translated prefixes. Each point has the same
distance from the true starting price as from the lower grid endpoint.
The remainder of each gap has nonnegative density and weight. -/
@[expose] public section
open Real Set MeasureTheory
namespace Sharp.Prices.Cert.State.Bounds

variable {b : Box} {s : State} {u : Data}
variable (hs : s.Bounds u) (hb : b.Contains u) (h : u.ranges) (hc : u.scalars)

private theorem remaining (hb : b.Contains u) (right : Bool) {y : ℕ}
    (hy : y ≤ b.stopX right) :
    val (b.low-y) ≤ u.b - (b.offset u right + val y) := by
  have he : b.stopX right ≤ b.low := by
    cases right
    · exact Nat.le_add_right _ _
    · exact le_rfl
  rw [val_sub (hy.trans he),Box.low, val_add]
  cases right
  · change val b.a + val b.h - val y ≤ u.b - (u.d - val b.d + val y)
    rw [Box.a,val_add]
    linarith only [hb.g.1,hb.h.1]
  · change val b.a + val b.h - val y ≤ u.b - (u.a - val b.a + val y)
    linarith only [hb.h.1]

include hs hb h hc in
theorem segment (right : Bool) (x y : ℕ) (hx : b.startX right ≤ x) (hxy : x ≤ y)
    (hy : y ≤ b.stopX right) :
    val (b.segment s right x y).1 ≤
      (∫ v in b.offset u right + val x..b.offset u right + val y, u.density u.σ v) ∧
    val (b.segment s right x y).2 ≤
      (∫ v in b.offset u right + val x..b.offset u right + val y, (u.b-v)*u.density u.σ v) := by
  have hz := remaining hb right hy
  have hz' := sub_nonneg.mp ((nn _).trans hz)
  have he := add_le_add_right (val_le.mpr hxy) (b.offset u right)
  have hzero : (0:ℝ) ≤
      (∫ v in b.offset u right + val x..b.offset u right + val y, u.density u.σ v) ∧
      0 ≤ (∫ v in b.offset u right + val x..b.offset u right + val y, (u.b-v)*u.density u.σ v) :=
    ⟨intervalIntegral.integral_nonneg he (fun v _ => (Data.density_bounds h hc v).1),
     intervalIntegral.integral_nonneg he (fun v hv => mul_nonneg
      (sub_nonneg.mpr (hv.2.trans hz')) (Data.density_bounds h hc v).1)⟩
  unfold Box.segment
  split
  · rename_i hM
    unfold Box.piece
    split
    · rename_i hj
      have hw : b.offset u right + val x + val (y-x) = b.offset u right + val y := by
        rw [val_sub hxy]
        ring
      rw [← hw] at hz ⊢
      refine moments_le (Nat.sub_pos_of_lt hj.1) hz (Data.density_integrable h hc) ?_
      intro t ht
      rw [val_sub hxy,show b.offset u right + val x + (val y - val x)*t =
        b.offset u right + line (val x) (val y) t by unfold line; ring]
      exact hs.density_line hb h hc hx hj.1 hy hM hj.2.1 hj.2.2 ht
    · exact (by simpa only [val_zero] using hzero)
  · exact (by simpa only [val_zero] using hzero)

include hs hb h hc in
theorem advance (hd : u.densities) : (b.advance s).Bounds u :=
  hs.advance_aux hb h hc hd (hs.segment hb h hc)

end Sharp.Prices.Cert.State.Bounds
