module

public import ProphetSecretary.Proofs.Fixed.Lengths
public import ProphetSecretary.Proofs.Fixed.CheckedBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The corner comparisons for C₁ from fix-num.tex:194–206. Instead of
bisecting marks and then inverting prices numerically, the certificate
specifies the pending duration. The mark is U of that duration, which
has exactly the specified pending duration by `pending_duration`.
The lower duration a and upper duration 0.99 work across the whole
rectangle, except that a = 0.5 needs the tighter upper duration in
the additional cutoff comparison. -/

open Real MeasureTheory Set

@[expose] public section
noncomputable section
namespace Sharp.Fixed.Param

variable {a r h l : ℝ}

theorem cost_mono_q {q Q : ℝ} (ha : 0 ≤ a) (har : a ≤ r) (hrh : r ≤ h)
    (hh : h ≤ 1) (hq : q ≤ Q) : cost q a r h ≤ cost Q a r h := by
  have h₂ : halfSq a r h ≤ 1/2 := by
    rw [← secondMoment ha har hrh hh]
    have hi := (moment ha har hrh hh 2).1
    have he : (∫ t in (0:ℝ)..1, len a r h t ^ 2) ≤ ∫ _ in (0:ℝ)..1, (1:ℝ) := by
      apply intervalIntegral.integral_mono_on zero_le_one hi intervalIntegrable_const
      intro t ht
      have hb : len a r h t ∈ Icc (0:ℝ) 1 := by
        unfold len pos
        split
        · exact ⟨le_max_right _ _, max_le (by linarith [ht.1]) zero_le_one⟩
        · exact ⟨(ha.trans har).trans (le_max_left _ _),
            max_le (hrh.trans hh) ((min_le_left _ _).trans hh)⟩
      simpa using pow_le_pow_left₀ hb.1 hb.2 2
    rw [intervalIntegral.integral_const, smul_eq_mul] at he
    linarith
  unfold cost
  linarith only [hq, mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr h₂)]

theorem cost_anti_h {q x y : ℝ} (hq : 0 ≤ q) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    cost q a r y ≤ cost q a r x := by
  have hy₀ := hx.trans hxy
  have hx₁ := hxy.trans hy
  have h₁ : 0 ≤ (x+y)/2 - (x^2 + x*y + y^2)/3 := by
    linarith only [mul_nonneg hx (sub_nonneg.mpr hx₁),
      mul_nonneg hy₀ (sub_nonneg.mpr hy), sq_nonneg (x-y)]
  have h₂ : 0 ≤ 1-(x+y)+(x^2+x*y+y^2)/3 := by
    linarith only [sq_nonneg (x-y), sq_nonneg (2-x-y)]
  unfold cost meanLen halfSq
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg h₂ (mul_nonneg hq h₁))]

theorem left_sign (hl : 0 < l) (hu : l ≤ 0.455) (ha : 0 < a) (ha₁ : a ≤ 1) :
    0 ≤ cost (exp (-l)) a a (spent l a a) := by
  have hlt : l*a < 1 := by linarith [mul_le_mul_of_nonneg_left ha₁ hl.le]
  obtain ⟨hs, hs'⟩ := spent_bounds hl ha le_rfl hlt ha₁
  have hq : (0.61:ℝ) ≤ exp (-l) := by
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (exp_pos l)]
    have hh := (Cutoff.exp_bounds (show (0.455:ℝ) ∈ Icc 0 1 by
      constructor <;> norm_num)).2
    have hb : Cutoff.upper 0.455 < 1.6 := by
      norm_num [Cutoff.upper, Cutoff.lower, Finset.sum_range_succ, Nat.factorial]
    linarith [Real.exp_le_exp.mpr hu]
  apply le_trans _ (cost_anti_h (exp_nonneg (-l)) (ha.le.trans hs) hs' le_rfl)
  apply le_trans _ (cost_mono_q ha.le le_rfl ha₁ le_rfl hq)
  unfold cost meanLen halfSq
  linarith

theorem right_sign (hl : 0 < l) (hu : l < 1) (ha : 0 < a) (ha₁ : a ≤ 0.64) :
    cost (exp (-l)) a 0.99 (spent l a 0.99) ≤ 0 := by
  have har : a ≤ 0.99 := by linarith
  obtain ⟨hs, hs'⟩ := spent_bounds hl ha har (by linarith : l*0.99 < 1) (by norm_num)
  apply (cost_anti_h (exp_nonneg (-l)) (by norm_num : (0:ℝ) ≤ 0.99) hs hs').trans
  apply (cost_mono_q ha.le har le_rfl (by norm_num)
    (Real.exp_le_one_iff.mpr (by linarith : -l ≤ 0))).trans
  unfold cost meanLen halfSq
  linarith [pow_le_pow_left₀ ha.le ha₁ 2]

end Sharp.Fixed.Param
