module

public import ProphetSecretary.Proofs.Fixed.CheckedBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The cutoff certificate of fix-num.tex:12–34. We use exactly the
610 closed cells [i/1000,(i+1)/1000] for 40 ≤ i < 650, including both
endpoints. Monotonicity carries each certified corner bound to the
entire cell. The formulas for the cap and gap are those of fix.tex:926–936. -/

open Real Set

namespace Sharp.Fixed.Cutoff

private theorem u_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    u x 0.9 ≤ u y 0.9 := by
  have hy := hx.trans_le hxy
  have h := convexOn_exp.secant_mono (a := 0) (x := x*0.9) (y := y*0.9)
    (mem_univ _) (mem_univ _) (mem_univ _) (by positivity) (by positivity)
    (by linarith)
  rw [Real.exp_zero, sub_zero, sub_zero, div_le_div_iff₀ (by positivity) (by positivity)] at h
  unfold u
  rw [div_le_div_iff₀ hx hy]
  linarith only [h]

private theorem b_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    log (1+0.723*y)/y ≤ log (1+0.723*x)/x := by
  have hy := hx.trans_le hxy
  have h := strictConcaveOn_log_Ioi.concaveOn.neg.secant_mono
    (a := 1) (x := 1+0.723*x) (y := 1+0.723*y) zero_lt_one
    (by apply mem_Ioi.mpr; positivity) (by apply mem_Ioi.mpr; positivity)
    (by linarith) (by linarith) (by linarith)
  simp only [Pi.neg_apply, Real.log_one, neg_zero, sub_zero] at h
  rw [div_le_div_iff₀ (by linarith) (by linarith)] at h
  rw [div_le_div_iff₀ hy hx]
  linarith only [h]

private theorem H_nonneg {v z : ℝ} (hv : v ∈ Icc (0:ℝ) 2)
    (hz : z ∈ Icc (0:ℝ) 1) : 0 ≤ H v z :=
  div_nonneg (by linarith [hv.2]) (denom_pos hv.1 hz).le

private theorem H_anti {v w z q : ℝ} (hv : 0 ≤ v) (hw : w ≤ 2) (hvw : v ≤ w)
    (hz : z ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) (hzq : z ≤ q) :
    H w q ≤ H v z := by
  unfold H
  rw [div_le_div_iff₀ (denom_pos (hv.trans hvw) hq) (denom_pos hv hz)]
  have h := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 0.723 - 0.277*v)
    (by linarith : 0 ≤ 0.723 - 0.277*w)) (sub_nonneg.mpr hzq)
  linarith only [h, hvw]

private theorem within {x y l : ℝ} (hx : 0 < x) (hy : y ≤ 1) (hl : l ∈ Icc x y)
    (hc : Good x y) :
    u l 0.9 < exp l ∧ 0.1 < u l 0.9*(1+success l*H (u l 0.9) (exp (-l))) -
      odds l*H (u l 0.9) (exp (-l)) - (1+odds l/2)*(log (1+0.723*l)/l) := by
  obtain ⟨hlx, hly⟩ := hl
  obtain ⟨hw, hu, _, hw', gap⟩ := hc
  have hl := hx.trans_le hlx
  have hy₀ := hl.trans_le hly
  have hx₁ := (hlx.trans hly).trans hy
  have ex := exp_bounds (show x ∈ Icc (0:ℝ) 1 from ⟨hx.le, hx₁⟩)
  have ey := exp_bounds (show y ∈ Icc (0:ℝ) 1 from ⟨hy₀.le, hy⟩)
  have hv : vL x ≤ u l 0.9 := by
    refine le_trans ?_ (u_mono hx hlx)
    have h := (exp_bounds (show x*0.9 ∈ Icc (0:ℝ) 1 from
      ⟨by positivity, by linarith⟩)).1
    exact div_le_div_of_nonneg_right (sub_le_sub h le_rfl) hx.le
  have hv' : u l 0.9 ≤ vH y := by
    refine le_trans (u_mono hl hly) ?_
    have h := (exp_bounds (show y*0.9 ∈ Icc (0:ℝ) 1 from
      ⟨by positivity, by linarith⟩)).2
    exact div_le_div_of_nonneg_right (sub_le_sub h le_rfl) hy₀.le
  have hv₀ := hu.le.trans hv
  have hv₂ := hv'.trans hw'.le
  have hq : exp (-l) ∈ Icc (0:ℝ) 1 :=
    ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (by linarith)⟩
  have hql : qL y ≤ exp (-l) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (exp_pos l) ((exp_le_exp.mpr hly).trans ey.2)
  have hqh : exp (-l) ≤ qH x := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (zero_lt_one.trans_le (one_le_lower hx.le))
      (ex.1.trans (exp_le_exp.mpr hlx))
  have hm := H_anti hv₀ hw'.le hv' hq (qH_range hx.le) hqh
  have hM := H_anti hu.le hv₂ hv (qL_range ⟨hy₀.le, hy⟩) hq hql
  have hm₀ := H_nonneg ⟨hv₀.trans hv', hw'.le⟩ (qH_range hx.le)
  have hw₀ := sub_nonneg.mpr (qH_range hx.le).2
  have h₁ := mul_le_mul hv (add_le_add_right
    (mul_le_mul (sub_le_sub_left hqh 1) hm hm₀ (sub_nonneg.mpr hq.2)) 1)
    (by exact add_nonneg zero_le_one (mul_nonneg hw₀ hm₀)) hv₀
  have ht₀ : 0 ≤ odds l := sub_nonneg.mpr (one_le_exp hl.le)
  have ht : odds l ≤ T y := sub_le_sub ((exp_le_exp.mpr hly).trans ey.2) le_rfl
  have h₂ := mul_le_mul ht hM (hm₀.trans hm) (ht₀.trans ht)
  have hb : log (1+0.723*l)/l ≤ B x :=
    (b_anti hx hlx).trans (div_le_div_of_nonneg_right
      (altLog_bound (by positivity)) hx.le)
  have hb₀ : 0 ≤ log (1+0.723*l)/l :=
    div_nonneg (Real.log_nonneg (by linarith)) hl.le
  have h₃ := mul_le_mul (show 1+odds l/2 ≤ 1+T y/2 by linarith)
    hb hb₀ (by linarith)
  exact ⟨hv'.trans_lt (hw.trans_le (ex.1.trans (exp_le_exp.mpr hlx))),
    gap.trans_le (sub_le_sub (sub_le_sub h₁ h₂) h₃)⟩

public theorem verified_endpoints (l : ℝ) (hl : l ∈ Icc 0.04 0.65) :
    let v := u l 0.9
    let b := log (1+0.723*l)/l
    let Hc := (0.723-0.277*v)/(1-0.723*success l+0.277*v*success l)
    v < exp l ∧ 0.1 < v*(1+success l*Hc)-odds l*Hc-(1+odds l/2)*b := by
  obtain ⟨hlo, hhi⟩ := hl
  let i := min ⌊1000*l⌋₊ 649
  have hi : 40 ≤ i := le_min (Nat.le_floor (by norm_num; linarith)) (by decide)
  have hi' : i < 650 := lt_of_le_of_lt (min_le_right _ _) (by decide)
  have h₁ : (40:ℝ) ≤ i := by exact_mod_cast hi
  have h₂ : (i:ℝ) < 650 := by exact_mod_cast hi'
  apply within (x := (i:ℝ)/1000) (y := ((i:ℝ)+1)/1000)
    (by linarith) (by linarith) _ (certified hi hi')
  constructor
  · have hi₀ : (i:ℝ) ≤ ⌊1000*l⌋₊ := by exact_mod_cast (min_le_left ⌊1000*l⌋₊ 649)
    linarith [Nat.floor_le (by linarith : 0 ≤ 1000*l)]
  · unfold i
    rcases le_total ⌊1000*l⌋₊ 649 with h|h
    · rw [min_eq_left h]
      linarith [Nat.lt_floor_add_one (1000*l)]
    · rw [min_eq_right h]
      norm_num
      linarith

end Sharp.Fixed.Cutoff
