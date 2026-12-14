module

public import ProphetSecretary.Proofs.Prices.Chords
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Exact integrals of the product of two affine factors, with the
constant weight and with the distance to the right endpoint. -/

@[expose] public section
open Real Set MeasureTheory
namespace Sharp.Prices.Cert

private theorem cubic_integral (A B C D : ℝ) :
    (∫ t in (0:ℝ)..1, A + B*t + C*t^2 + D*t^3) = A + B/2 + C/3 + D/4 := by
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_id,integral_pow,integral_pow,smul_eq_mul]
  norm_num
  ring

private theorem line_integrals (P Q U V : ℝ) :
    (∫ t in (0:ℝ)..1, line P Q t * line U V t) =
      (2*(P*U) + (P*V+Q*U) + 2*(Q*V))/6 ∧
    (∫ t in (0:ℝ)..1, (1-t)*(line P Q t * line U V t)) =
      (3*(P*U) + (P*V+Q*U) + Q*V)/12 := by
  let A := P*U
  let B := P*V+Q*U-2*P*U
  let C := (Q-P)*(V-U)
  constructor
  · have he : (fun t => line P Q t * line U V t) =
        fun t => A + B*t + C*t^2 + 0*t^3 := by
      funext t
      unfold line A B C
      ring
    rw [he,cubic_integral]
    unfold A B C
    ring
  · have he : (fun t => (1-t)*(line P Q t * line U V t)) =
        fun t => A + (B-A)*t + (C-B)*t^2 + (-C)*t^3 := by
      funext t
      unfold line A B C
      ring
    rw [he,cubic_integral]
    unfold A B C
    ring

private theorem unit_moments {F : ℝ → ℝ} {P Q U V : ℕ}
    (hi : IntervalIntegrable F volume 0 1)
    (h : ∀ t ∈ Ioo (0:ℝ) 1, line (val P) (val Q) t * line (val U) (val V) t ≤ F t) :
    let a := dn P U
    let b := dn P V + dn Q U
    let c := dn Q V
    val ((2*a+b+2*c)/6) ≤ (∫ t in (0:ℝ)..1, F t) ∧
    val ((3*a+b+c)/12) ≤ (∫ t in (0:ℝ)..1, (1-t)*F t) := by
  let L := fun t => line (val P) (val Q) t * line (val U) (val V) t
  have hc : Continuous L := by unfold L line; fun_prop
  have ha := dn_le P U
  have hb := add_dn (dn_le P V) (dn_le Q U)
  have hd := dn_le Q V
  obtain ⟨hm,hw⟩ := line_integrals (val P) (val Q) (val U) (val V)
  constructor
  · refine le_trans ?_ (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
      (hc.intervalIntegrable _ _) hi h)
    unfold L
    rw [hm]
    exact fl6 (add_dn (add_dn (double_dn ha) hb) (double_dn hd))
  · refine le_trans ?_ (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
      (f := fun t => (1-t)*L t) (g := fun t => (1-t)*F t)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hi.continuousOn_mul (by fun_prop))
      (fun t ht => mul_le_mul_of_nonneg_left (h t ht) (sub_nonneg.mpr ht.2.le)))
    unfold L
    rw [hw]
    have ha' : val (3*dn P U) ≤ 3*(val P*val U) := by
      rw [val_mul']
      norm_num
      exact ha
    simpa only [Nat.cast_ofNat] using fl_of 12 (add_dn (add_dn ha' hb) hd)

private theorem affine_change (f : ℝ → ℝ) (a w : ℝ) :
    (∫ x in a..a+w, f x) = w * ∫ t in (0:ℝ)..1, f (a+w*t) := by
  simpa only [mul_zero,add_zero,mul_one,smul_eq_mul] using
    (intervalIntegral.smul_integral_comp_add_mul (a:=0) (b:=1) f w a).symm

theorem moments_le {f : ℝ → ℝ} {a b : ℝ} {w z P Q U V : ℕ}
    (hw : 0 < w) (hz : val z ≤ b - (a + val w))
    (hf : ∀ x y, IntervalIntegrable f volume x y)
    (h : ∀ t ∈ Ioo (0:ℝ) 1,
      line (val P) (val Q) t * line (val U) (val V) t ≤ f (a + val w*t)) :
    val (moments w z P Q U V).1 ≤ (∫ x in a..a+val w, f x) ∧
    val (moments w z P Q U V).2 ≤ (∫ x in a..a+val w, (b-x)*f x) := by
  let F (t : ℝ) := f (a+val w*t)
  have hi : IntervalIntegrable F volume 0 1 := by
    simpa only [sub_self,add_sub_cancel_left,zero_div,div_self (val_pos.mpr hw).ne'] using
      ((hf a (a+val w)).comp_add_left a).comp_mul_left (c:=val w)
  obtain ⟨hm,hi'⟩ := unit_moments hi h
  have hm' := dn_of (le_refl (val w)) hm
  constructor
  · rw [affine_change]
    exact hm'
  · have he : (fun t => (b-(a+val w*t))*f (a+val w*t)) =
        (fun t => (b-(a+val w))*F t + val w*((1-t)*F t)) := by
      funext t
      unfold F
      ring
    rw [affine_change,he,intervalIntegral.integral_add (hi.const_mul _)
        ((hi.continuousOn_mul (g:=fun t => 1-t) (by fun_prop)).const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      mul_add,mul_left_comm (val w) (b-(a+val w))]
    exact add_dn (dn_of hz hm') (dn_of le_rfl (dn_of le_rfl hi'))

end Sharp.Prices.Cert
