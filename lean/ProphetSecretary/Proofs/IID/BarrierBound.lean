module

public import ProphetSecretary.Proofs.IID.BarrierRead
public import ProphetSecretary.Proofs.IID.BarrierMul
import Mathlib.Tactic.Ring

@[expose] public section
open Real Set MeasureTheory

namespace Sharp.IID.Upper.Barrier

private lemma area_integral {f : Coeffs} (hf : f.length ≤ 68) (x : ℝ) :
    readP (area f) x = ∫ u in (0:ℝ)..x, piece f u := by
  rw [readP_area, piece_primitive f x hf]

private lemma piece_cut {f : Coeffs} (hf : f.length ≤ 68)
    (hm : MonotoneOn (piece f) (Icc 0 1)) {t y z ε : ℝ} (ht : 0 ≤ t)
    (hz : z ∈ Icc 0 1) (he : 0 ≤ ε)
    (hl : z = 0 ∨ t * piece f z - y ≤ ε) (hr : z = 1 ∨ y - t * piece f z ≤ ε) :
    (∫ u in (0:ℝ)..1, pos (t * piece f u - y)) ≤
      t * (readP (area f) 1 - readP (area f) z) + y * (z - 1) + ε := by
  refine (stop_loss_cut (piece_cont f) hm ht hz he hl hr).trans_eq ?_
  have hi := intervalIntegral.integral_add_adjacent_intervals
    ((piece_cont f).intervalIntegrable (0:ℝ) z)
    ((piece_cont f).intervalIntegrable z (1:ℝ)) (μ := volume)
  rw [intervalIntegral.integral_sub ((piece_cont f).intervalIntegrable _ _ |>.const_mul _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, eq_sub_iff_add_eq'.mpr hi,
      area_integral hf, area_integral hf]
  ring

private lemma cut_mem {z : Coeffs} (hc : (Cut.middle z).ok = true)
    {x : ℝ} (hx : x ∈ Icc 0 1) : readP z x ∈ Icc 0 1 := by
  simp only [Cut.ok, Bool.and_eq_true, decide_eq_true_eq] at hc
  have h₀ := (top_le (scale (-1) z) hx).trans (num_le.mpr hc.2)
  have h₁ := (top_le z hx).trans (num_le.mpr hc.1)
  rw [readP_neg, num_zero, neg_nonpos] at h₀
  rw [num_D] at h₁
  exact ⟨h₀,h₁⟩

private lemma error_up (T Y p : Coeffs) {x : ℝ} (hx : x ∈ Icc 0 1) :
    readP T x * readP p x - readP Y x ≤ num (top (subP (prod T p) Y)) := by
  refine le_trans ?_ (top_le _ hx)
  rw [readP_subP]
  exact sub_le_sub (prod_le _ _ hx) le_rfl

private lemma error_down (T Y p : Coeffs) {x : ℝ} (hx : x ∈ Icc 0 1) :
    readP Y x + readP T x * readP p x ≤ num (top (plus Y (prod T p))) := by
  refine le_trans ?_ (top_le _ hx)
  rw [readP_plus]
  exact add_le_add le_rfl (prod_le _ _ hx)

/-- The integer upper bound pays for the worst residual at the proposed cut.
The right tail uses a lower bound for the integrated mark up to that cut. -/
theorem bound_le (f T Y : Coeffs) (c : Cut) (hf : f.length ≤ 68)
    (hm : MonotoneOn (piece f) (Icc 0 1)) (hc : c.ok = true)
    {x : ℝ} (hx : x ∈ Icc 0 1) (ht : 0 ≤ readP T x) :
    (∫ z in (0:ℝ)..1, pos (readP T x * piece f z - readP Y x)) ≤
      readP (bound f T Y c) x := by
  cases c with
  | start =>
    have he := error_down T Y [-(evalZ (mark f) 0)] hx
    rw [readP_singleton, num_neg, num_eval, Int.cast_zero, readP_mark,
      mul_neg, ← sub_eq_add_neg] at he
    have hu := piece_cut hf hm (y := readP Y x) ht (left_mem_Icc.mpr zero_le_one)
      (le_max_left 0 _) (.inl rfl) (.inr (he.trans (le_max_right _ _)))
    refine hu.trans ?_
    rw [bound, readP_plus, readP_subP, readP_singleton, num_max, num_zero,
      area_integral hf 0, intervalIntegral.integral_same, sub_zero, zero_sub, mul_neg,
      mul_one, ← sub_eq_add_neg]
    apply add_le_add _ le_rfl
    apply sub_le_sub _ le_rfl
    have hp := prod_le T [evalZ (area f) 1] hx
    rwa [readP_singleton, num_eval, Int.cast_one] at hp
  | stop =>
    have he := error_up T Y [evalZ (mark f) 1] hx
    rw [readP_singleton, num_eval, Int.cast_one, readP_mark] at he
    have hu := piece_cut hf hm (y := readP Y x) ht (right_mem_Icc.mpr zero_le_one)
      (le_max_left 0 _) (.inr (he.trans (le_max_right _ _))) (.inl rfl)
    simpa only [bound, readP_singleton, num_max, num_zero, sub_self, mul_zero,
      zero_add] using hu
  | middle z =>
    have hz := cut_mem hc hx
    have h₁ := composeUp_le z (mark f) hx hz.1
    have h₂ := composeDown_le z (mark f) hx hz.1
    rw [readP_mark] at h₁ h₂
    have hl := (sub_le_sub (mul_le_mul_of_nonneg_left h₁ ht) le_rfl).trans
      (error_up T Y (composeUp z (mark f)) hx)
    have hneg := error_down T Y (scale (-1) (composeDown z (mark f))) hx
    rw [readP_neg, mul_neg, ← sub_eq_add_neg] at hneg
    have hr := (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left h₂ ht)).trans hneg
    have hu := piece_cut hf hm (y := readP Y x) ht hz (le_max_left 0 _)
      (.inr (hl.trans (le_max_of_le_right (le_max_left _ _))))
      (.inr (hr.trans (le_max_of_le_right (le_max_right _ _))))
    refine hu.trans ?_
    rw [bound, readP_plus, readP_plus, readP_singleton, num_max, num_max, num_zero]
    apply add_le_add _ le_rfl
    refine add_le_add (le_trans ?_ (prod_le _ _ hx)) (le_trans ?_ (prod_le _ _ hx))
    · rw [readP_subP, readP_singleton, num_eval, Int.cast_one]
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub le_rfl (composeDown_le z (area f) hx hz.1)) ht
    · rw [readP_subP, readP_oneP]

end Sharp.IID.Upper.Barrier
