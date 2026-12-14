module

public import ProphetSecretary.Proofs.Fixed.Corners
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The additional check on rectangles touching a = 0.5 in fix-num.tex:202–204.
Our cells bisect the same rate interval. We certify a duration r and use
zₕ = U(r), exactly as in the two corner comparisons of the appendix.
As in the cutoff check, use the degree-14 polynomial and twice the
next term for exp at positive arguments. At negative arguments take
reciprocals. Exact rational arithmetic avoids fixed-point roundoff. -/

open Real Set Sharp.Fixed.Cutoff
@[expose] public section
noncomputable section
namespace Sharp.Fixed.Param

def cLo (x : ℝ) := 0.5 - (1-1/upper (x*0.5))/x
def cHi (x : ℝ) := 0.5 - (1-1/lower (x*0.5))/x
def bounds (x y r h : ℝ) :=
  0 < x ∧ y < 1 ∧ 0.5 ≤ r ∧ r < 1 ∧ r ≤ h ∧ h ≤ 1 ∧
  h ≤ r+cLo x/(r*y) ∧ cHi y ≤ r ∧
  cost (qH x) 0.5 r h ≤ 0 ∧
  (upper (y*0.5)-1)/y <
    (lower (x*0.565)-1)/x * ((1-cHi y/r)*(1/upper (y*(r-0.5))))

private theorem c_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    delta (x*0.5)/x ≤ delta (y*0.5)/y := by
  have hy := hx.trans_le hxy
  have h := convexOn_exp.secant_mono (a := 0) (x := -(y*0.5)) (y := -(x*0.5))
    (mem_univ _) (mem_univ _) (mem_univ _) (by linarith) (by linarith) (by linarith)
  rw [Real.exp_zero, sub_zero, sub_zero, div_neg, div_neg] at h
  unfold delta
  rw [div_le_div_iff₀ hx hy]
  field_simp at h
  rw [mul_comm (0.5:ℝ) x] at h
  linarith

private theorem u_mono {x y a : ℝ} (hx : 0 < x) (hxy : x ≤ y) (ha : 0 < a) :
    u x a ≤ u y a := by
  have hy := hx.trans_le hxy
  have h := convexOn_exp.secant_mono (a := 0) (x := x*a) (y := y*a)
    (mem_univ _) (mem_univ _) (mem_univ _) (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right hxy ha.le)
  rw [Real.exp_zero, sub_zero, sub_zero] at h
  unfold u
  field_simp at h ⊢
  linarith

private theorem neg_exp {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    exp (-x) ∈ Icc (1/upper x) (1/lower x) := by
  rw [Real.exp_neg, ← one_div]
  exact ⟨one_div_le_one_div_of_le (exp_pos x) (exp_bounds hx).2,
    one_div_le_one_div_of_le (zero_lt_one.trans_le (one_le_lower hx.1)) (exp_bounds hx).1⟩

private theorem c_bounds {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) :
    delta (x*0.5)/x ∈ Icc (cLo x) (cHi x) := by
  obtain ⟨h₁, h₂⟩ := neg_exp (show x*0.5 ∈ Icc (0:ℝ) 1 from ⟨by positivity, by linarith⟩)
  unfold cLo cHi delta
  rw [show (x*0.5-1+exp (-(x*0.5)))/x = 0.5-(1-exp (-(x*0.5)))/x by
    field_simp; ring]
  constructor
  · exact sub_le_sub_left (div_le_div_of_nonneg_right (sub_le_sub_left h₁ 1) hx.le) _
  · exact sub_le_sub_left (div_le_div_of_nonneg_right (sub_le_sub_left h₂ 1) hx.le) _

def UpperWitness (l : ℝ) :=
  ∃ r : ℝ, 0.5 ≤ r ∧ r < 1 ∧ cost (exp (-l)) 0.5 r (spent l 0.5 r) ≤ 0 ∧
    u l 0.5 < u l 0.565*(1-l*(affine l 0.5).U r)

theorem upperWitness_of_bounds {x y r h l : ℝ} (ht : bounds x y r h)
    (hl : l ∈ Icc x y) : UpperWitness l := by
  obtain ⟨hx, hy, hr, hr₁, hrh, hh, hh₀, hc, hsign, hcut⟩ := ht
  obtain ⟨hxl, hly⟩ := hl
  have hl := hx.trans_le hxl
  have hy₀ := hl.trans_le hly
  have hr₀ : 0 < r := by linarith
  have hlt : l*r < 1 := by linarith [mul_lt_mul_of_pos_left hr₁ hl]
  have hD : 0 < delta (l*0.5) := (delta_bounds (by positivity : 0 < l*0.5)).1
  have hD₁ : delta (l*0.5) < l*r := delta_lt hl (by norm_num) hr hlt
  have hs : h ≤ spent l 0.5 r := by
    refine le_min ?_ hh
    have H := Real.log_le_sub_one_of_pos
      (sub_pos.mpr ((div_lt_one (mul_pos hl hr₀)).mpr hD₁))
    have h₀ := (c_bounds hx (by linarith)).1.trans (c_mono hx hxl)
    have h₁ : cLo x/(r*y) ≤ (delta (l*0.5)/l)/(r*l) :=
      (div_le_div_of_nonneg_right h₀ (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hly hr₀.le))
    have H' := div_le_div_of_nonneg_right H hl.le
    have he : (1 - delta (l*0.5)/(l*r) - 1)/l = -((delta (l*0.5)/l)/(r*l)) := by
      field_simp
      ring
    rw [he] at H'
    linarith only [hh₀, h₁, H']
  have hsr := spent_bounds hl (by norm_num : (0:ℝ) < 0.5) hr hlt hr₁.le
  refine ⟨r, hr, hr₁, ?_, ?_⟩
  · have hq : exp (-l) ≤ qH x :=
      (Real.exp_le_exp.mpr (neg_le_neg hxl)).trans
        (neg_exp (show x ∈ Icc (0:ℝ) 1 from ⟨hx.le, by linarith⟩)).2
    exact (cost_anti_h (exp_nonneg (-l)) (hr₀.le.trans hrh) hs hsr.2).trans
      ((cost_mono_q (by norm_num) hr hrh hh hq).trans hsign)
  · have h₁ := (exp_bounds (show y*0.5 ∈ Icc (0:ℝ) 1 from ⟨by positivity, by linarith⟩)).2
    have h₂ := (exp_bounds (show x*0.565 ∈ Icc (0:ℝ) 1 from ⟨by positivity, by linarith⟩)).1
    have h₃ : (lower (x*0.565)-1)/x ≤ u l 0.565 :=
      (div_le_div_of_nonneg_right (sub_le_sub h₂ le_rfl) hx.le).trans (u_mono hx hxl (by norm_num))
    have h₄ := (u_mono hl hly (by norm_num : (0:ℝ) < 0.5)).trans
      (div_le_div_of_nonneg_right (sub_le_sub h₁ le_rfl) hy₀.le)
    have h₅ := (c_mono hl hly).trans (c_bounds hy₀ hy.le).2
    have h₆ : delta (l*0.5)/(l*r) ≤ cHi y/r := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right h₅ hr₀.le
    have h₇ := (neg_exp (show y*(r-0.5) ∈ Icc (0:ℝ) 1 from
      ⟨mul_nonneg hy₀.le (sub_nonneg.mpr hr), by linarith [mul_lt_mul_of_pos_left hr₁ hy₀]⟩)).1
    have h₈ : exp (-(y*(r-0.5))) ≤ exp (-l*(r-0.5)) := by
      apply Real.exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_right hly (sub_nonneg.mpr hr)]
    have h₉ : 0 ≤ 1/upper (y*(r-0.5)) := by
      apply one_div_nonneg.mpr
      exact (exp_nonneg _).trans (exp_bounds
        ⟨mul_nonneg hy₀.le (sub_nonneg.mpr hr), by linarith [mul_lt_mul_of_pos_left hr₁ hy₀]⟩).2
    have h₁₀ := sub_nonneg.mpr ((div_le_one hr₀).mpr hc)
    rw [after_eq hl (by norm_num) hr]
    exact (h₄.trans_lt hcut).trans_le (mul_le_mul h₃
      (mul_le_mul (sub_le_sub_left h₆ 1) (h₇.trans h₈) h₉
        (h₁₀.trans (sub_le_sub_left h₆ 1))) (mul_nonneg h₁₀ h₉)
        (div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) hl.le))

end Sharp.Fixed.Param
