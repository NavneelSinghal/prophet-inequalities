module

public import ProphetSecretary.Proofs.Fixed.DirectRowScore
public import ProphetSecretary.Proofs.Fixed.DirectRowSplit
public import ProphetSecretary.Proofs.Fixed.CheckMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Upper bound on the positive layers in the fixed-order tables.
The duration brackets isolate an initial interval where the price
is at most the mark, and a short interval whose contribution is
bounded by the width times the largest remaining surplus. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology
namespace Sharp.Fixed.DirectCheck.Band
open Loss RaisedCheck CheckMoment

private theorem layer {f w : Fn} {r p x : ℝ} (hf : MonotoneOn f unit)
    (hc : ContinuousOn f unit) (hw : ContinuousOn w unit)
    (hu : ∀ s ∈ unit, w s ≤ 1) (hr : r ∈ unit) (hp : p ∈ Icc r 1)
    (hlo : f r ≤ x) (hhi : p = 1 ∨ x ≤ f p) :
    (∫ s in (0:ℝ)..1, w s * pos (x-f s)) ≤
      (∫ s in (0:ℝ)..r, w s * (x-f s)) + (p-r)*pos (x-f r) := by
  let g := fun s => w s * pos (x-f s)
  have hg : ContinuousOn g unit :=
    hw.mul ((continuousOn_const.sub hc).sup continuousOn_const)
  have hi {u v : ℝ} (h₁ : 0 ≤ u) (h₂ : u ≤ v) (h₃ : v ≤ 1) :
      IntervalIntegrable g volume u v := by
    refine ContinuousOn.intervalIntegrable (hg.mono ?_)
    rw [uIcc_of_le h₂]
    exact Icc_subset_Icc h₁ h₃
  have hp' : p ∈ unit := ⟨hr.1.trans hp.1,hp.2⟩
  have h₀ := hi le_rfl hr.1 hr.2
  have h₁ := hi hr.1 hp.1 hp.2
  have h₂ := hi hp'.1 hp'.2 le_rfl
  have he : (∫ s in p..1, g s) = 0 := by
    rcases hhi with rfl|hhi
    · exact intervalIntegral.integral_same
    refine (intervalIntegral.integral_congr (g:=fun _ => 0) ?_).trans (by simp)
    rw [uIcc_of_le hp.2]
    intro s hs
    have hh := hhi.trans (hf hp' ⟨hp'.1.trans hs.1,hs.2⟩ hs.1)
    simp [g,show pos (x-f s) = 0 from max_eq_right (sub_nonpos.mpr hh)]
  change (∫ s in (0:ℝ)..1, g s) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (h₀.trans h₁) h₂,he,add_zero,
    ← intervalIntegral.integral_add_adjacent_intervals h₀ h₁]
  apply add_le_add
  · apply le_of_eq
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hr.1]
    intro s hs
    have hh := (hf ⟨hs.1,hs.2.trans hr.2⟩ hr hs.2).trans hlo
    exact congrArg (w s * ·) (max_eq_left (sub_nonneg.mpr hh))
  refine le_trans (intervalIntegral.integral_mono_on hp.1 h₁
    (intervalIntegrable_const (c:=pos (x-f r))) ?_) ?_
  · intro s hs
    have hs' : s ∈ unit := ⟨hr.1.trans hs.1,hs.2.trans hp.2⟩
    exact (mul_le_of_le_one_left (show 0 ≤ pos (x-f s) from le_max_right _ _)
      (hu s hs')).trans (max_le_max (sub_le_sub_left (hf hr hs' hs.1) _) le_rfl)
  rw [intervalIntegral.integral_const,smul_eq_mul]


theorem profile_le {d : Band} {r b : ℝ} {j : Bracket} (hr : r ∈ Icc d.l d.L)
    (hb : b ∈ Icc d.a d.A) (m : Cell) (hj : j.Valid d.L d.A m.hi) :
    profile d.L d.A d.a m.hi ≤ d.prof m j := by
  have hl := d.low.trans_le (hr.1.trans hr.2)
  have hu : d.L < 1 := d.high.trans_lt (by norm_num)
  have ha := d.left.trans_le (hb.1.trans hb.2)
  have hβ : d.a ∈ unit := ⟨d.left.le,(hb.1.trans hb.2).trans d.right.le⟩
  have hp := Linear.bellman hl hu ⟨ha,d.right⟩
  have hv : ContinuousOn (affine d.L d.A).v unit := fun s _ =>
    (Linear.v_deriv hl d.A s).continuousAt.continuousWithinAt
  have hp₁ := layer (w:=fun s => s) hp.mono hp.cont continuousOn_id (fun _ hs => hs.2)
    hj.pending hj.pending' hj.Ulo hj.Uhi
  have hp₂ := layer (w:=fun s => 1-max d.a s) hp.spent hv
    (continuousOn_const.sub (continuousOn_const.sup continuousOn_id))
    (fun s _ => sub_le_self _ (hβ.1.trans (le_max_left _ s)))
    hj.spent hj.spent' hj.vlo hj.vhi
  rw [profile_eq hl ha hβ,prof,prefU_eq hl ha hj.pending,prefV_eq hl ha hj.spent _ hβ,Bracket.gap]
  exact (add_le_add hp₁ hp₂).trans_eq (add_add_add_comm _ _ _ _)

end Sharp.Fixed.DirectCheck.Band
