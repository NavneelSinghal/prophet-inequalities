module

public import ProphetSecretary.Proofs.Fixed.GainPointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The two shaded triangles in fix.tex:529–585. The line crosses d
on the left because f_A(0)=0, and on the right because B(all,1)>d.
The area is height squared divided by twice the slope bound. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Fixed.Gain
open Loss Reduction

theorem area {d L w : ℝ} (hL : 0 < L) (hw : 0 ≤ w) (hd : d ≤ w*L) :
    (pos d)^2/(2*L) ≤ ∫ x in (0:ℝ)..w, pos (d-x*L) := by
  rcases le_total d 0 with hneg|hpos
  · rw [pos, max_eq_right hneg, zero_pow (by decide : 2 ≠ 0), zero_div]
    exact intervalIntegral.integral_nonneg hw fun _ _ => le_max_right _ _
  have hx := (div_le_iff₀ hL).mpr hd
  have hc : Continuous (fun x => pos (d-x*L)) := by unfold pos; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (0:ℝ) (d/L)) (hc.intervalIntegrable _ _)]
  refine le_add_of_le_of_nonneg ?_ (intervalIntegral.integral_nonneg hx
    (fun _ _ => le_max_right _ _))
  have he : EqOn (fun x => pos (d-x*L)) (fun x => d-x*L) (uIcc 0 (d/L)) := by
    rw [uIcc_of_le (div_nonneg hpos hL.le)]
    intro x h
    exact max_eq_left (sub_nonneg.mpr ((le_div_iff₀ hL).mp h.2))
  rw [intervalIntegral.integral_congr he,
    intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_id,
    smul_eq_mul, pos, max_eq_left hpos]
  apply le_of_eq
  field_simp
  ring

theorem expect_empty (S : Finset ℕ) (f : Finset ℕ → ℝ) :
    expect (fun _ => 0) S f = f ∅ := by
  induction S using Finset.induction_on with
  | empty => simp [expect,weight]
  | @insert i S hi ih => simp [split_expect _ _ hi,ih]

variable {F : Reduction} {A : Finset ℕ} {H : ℝ}

theorem left_crossing (h : F.base) (hA : ↑A ⊆ F.labels)
    (he : ∀ i ∈ F.labels, F.e i ∈ Icc 0 H) :
    b F F.a A - F.d ≤ F.a*F.Lavg H := by
  have ha := (a_mem h).1
  have hh := left_mean h hA he (H_nonneg h he) ha.le (p := fun _ => 0)
    (fun _ _ => ⟨le_rfl,zero_le_one⟩) (fun i hi => by
      rw [sub_zero, sub_zero, mul_add, mul_one_div_cancel ha.ne']
      exact le_add_of_nonneg_right (mul_nonneg ha.le (odds_pos h (hA hi)).le))
  rw [expect_empty, sub_zero, show b F 0 ∅ = 0 by simp [b], sub_zero] at hh
  exact (sub_le_self _ (d_pos h).le).trans hh

theorem right_crossing (h : F.base) (hA : ↑A ⊆ F.labels)
    (he : ∀ i ∈ F.labels, F.e i ∈ Icc 0 H) (hb : F.d < F.E.B F.labels 1) :
    F.d - b F F.a A ≤ (1-F.a)*F.Lavg H := by
  have hall := b_eq h (finite h).toFinset 1
  rw [Set.Finite.coe_toFinset] at hall
  rw [hall] at hb
  rw [mul_comm]
  exact (sub_le_sub_right hb.le _).trans (chord_bound h hA he)

theorem areas (h : F.base) (hA : ↑A ⊆ F.labels)
    (he : ∀ i ∈ F.labels, F.e i ∈ Icc 0 H) (hb : F.d < F.E.B F.labels 1) :
    (b F F.a A-F.d)^2/(2*F.Lavg H) ≤
      (∫ s in (0:ℝ)..F.a, edge F H true s A) + ∫ s in F.a..1, edge F H false s A := by
  have ha := a_mem h
  have hL := zero_lt_one.trans_le (Lavg_ge_one h he)
  have hl := area hL ha.1.le (left_crossing h hA he)
  have hr := area hL (sub_nonneg.mpr ha.2.le) (right_crossing h hA he hb)
  have h₀ := intervalIntegral.integral_comp_sub_left (a := 0) (b := F.a)
    (fun x => pos (b F F.a A-F.d-x*F.Lavg H)) F.a
  have h₁ := intervalIntegral.integral_comp_add_left (a := 0) (b := 1-F.a)
    (fun x => pos (F.d-b F F.a A-(x-F.a)*F.Lavg H)) F.a
  rw [sub_self,sub_zero] at h₀
  simp only [add_sub_cancel_left,add_zero,add_sub_cancel] at h₁
  rw [← h₀] at hl
  rw [h₁] at hr
  refine le_trans (le_of_eq ?_) (add_le_add hl hr)
  rw [← add_div]
  congr 1
  unfold pos
  rcases le_total F.d (b F F.a A) with hh|hh
  · rw [max_eq_left (sub_nonneg.mpr hh),max_eq_right (sub_nonpos.mpr hh)]
    ring
  · rw [max_eq_right (sub_nonpos.mpr hh),max_eq_left (sub_nonneg.mpr hh)]
    ring

end Sharp.Fixed.Gain
