module

public import ProphetSecretary.Proofs.Windows.StripKernelGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Clearing denominators on one Y bracket. The affine bounds on R=1/L,
H, mass and moment come from the anchor estimates. The three scalar
comparisons below are the two end coefficients and the doubled middle
coefficient checked in window_strip_exact.cpp at a fixed probability. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Sharp.Windows.StripDP.Kernel
open Single

variable {a : Test} {Y b t x z : ℝ}

theorem Setup.average (h : Setup a) (hp : Positive a.p.L b Y) {R H A C : ℝ}
    (hr : 1/a.p.L Y ≤ R) (hh : a.p.H Y ≤ H) (ha : A ≤ mass a.p.L b Y)
    (hc : moment a.p a.p.L b Y ≤ C) :
    (R+b*A)*K a.p a.p.L b Y ≤ R*H+b*C := by
  let k := K a.p a.p.L b Y
  let r := 1/a.p.L Y
  have hp' := hp.pos Y hp.hy
  have h₀ : 0 ≤ k := by simpa [Weights.H] using (hp.K_between h.hp).1
  have hr' : 0 < r := one_div_pos.mpr hp'
  have he : k * den a.p.L b Y = a.p.H Y + b*a.p.L Y*moment a.p a.p.L b Y :=
    div_mul_cancel₀ _ hp.den_pos.ne'
  have he' : (r+b*mass a.p.L b Y)*k = r*a.p.H Y+b*moment a.p a.p.L b Y := by
    apply mul_left_cancel₀ hp'.ne'
    have hrl : a.p.L Y*r = 1 := mul_one_div_cancel hp'.ne'
    rw [← mul_assoc,mul_add,hrl]
    unfold den at he
    linear_combination he - a.p.H Y * hrl
  change r ≤ R at hr
  change (R+b*A)*k ≤ _
  have hx : k ≤ a.p.H Y := (hp.K_between h.hp).2
  linarith only [he',mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hr),
    mul_le_mul_of_nonneg_left hh (hr'.le.trans hr),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hp.hb) h₀,
    mul_le_mul_of_nonneg_left hc hp.hb]

theorem line_le {u A B C D : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (ha : A ≤ C) (hb : B ≤ D) :
    line u A B ≤ line u C D :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu.2))
    (mul_le_mul_of_nonneg_left hb hu.1)

theorem product_line {A B C D : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (hab : A ≤ B) (hcd : C ≤ D) :
    line z A B * line z C D ≤ line z (A*C) (B*D) := by
  have hp := mul_nonneg (mul_nonneg hz.1 (sub_nonneg.mpr hz.2))
    (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd))
  unfold line
  linarith only [hp]

/-- At fixed probability, the five lines are functions of the normalized
position between the two common anchors. -/
structure Band where
  R : Ends
  H : Ends
  A : Ends
  C : Ends
  T : Ends

namespace Band
variable (w : Band)

def denLine (b : ℝ) : Ends :=
  ⟨w.R.first+b*w.A.first,w.R.last+b*w.A.last⟩

def numerator (x b : ℝ) : Ends :=
  ⟨x*(w.R.first*w.H.first+b*w.C.first),x*(w.R.last*w.H.last+b*w.C.last)⟩

def affine (k s t : ℝ) : Ends :=
  ⟨k+s*(w.T.first-t),k+s*(w.T.last-t)⟩

structure At (a : Test) (b Y z : ℝ) : Prop where
  R : 1/a.p.L Y ≤ w.R.eval z
  H : a.p.H Y ≤ w.H.eval z
  A : w.A.eval z ≤ mass a.p.L b Y
  C : moment a.p a.p.L b Y ≤ w.C.eval z

structure Control (x b k s t : ℝ) : Prop where
  R : w.R.first ≤ w.R.last
  H : w.H.first ≤ w.H.last
  slope : 0 ≤ s
  d₀ : 0 < (w.denLine b).first
  d₁ : 0 < (w.denLine b).last
  first : (w.numerator x b).first ≤ (w.denLine b).first * (w.affine k s t).first
  last : (w.numerator x b).last ≤ (w.denLine b).last * (w.affine k s t).last
  middle : (w.numerator x b).first + (w.numerator x b).last ≤
    (w.denLine b).first * (w.affine k s t).last + (w.denLine b).last * (w.affine k s t).first

variable {w} {k s time : ℝ}

theorem Control.cleared (h : w.Control x b k s t) (hz : z ∈ Icc (0:ℝ) 1) :
    (w.numerator x b).eval z ≤ (w.denLine b).eval z * (k+s*(w.T.eval z-t)) := by
  have hp := quad_nonneg hz (sub_nonneg.mpr h.first)
    (div_nonneg (sub_nonneg.mpr h.middle) (show (0:ℝ) ≤ 2 by norm_num)) (sub_nonneg.mpr h.last)
  simp only [quad,affine,Ends.eval,line] at hp ⊢
  linarith only [hp]

theorem Control.bound (h : w.Control x b k s t) (ha : Setup a)
    (hp : Positive a.p.L b Y) (hx : 0 ≤ x) (hz : z ∈ Icc (0:ℝ) 1)
    (hw : w.At a b Y z) (ht : w.T.eval z ≤ time) :
    x*K a.p a.p.L b Y ≤ k+s*(time-t) := by
  have hd : 0 < (w.denLine b).eval z := by
    rcases hz.1.eq_or_lt with he|hu
    · simpa [Ends.eval,line,← he] using h.d₀
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hz.2) h.d₀.le) (mul_pos hu h.d₁)
  have he : (w.denLine b).eval z = w.R.eval z+b*w.A.eval z := by
    simp only [denLine,Ends.eval,line]; ring
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub ht (le_refl t)) h.slope))
  apply le_of_mul_le_mul_left _ hd
  refine le_trans ?_ (h.cleared hz)
  rw [he,mul_left_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (ha.average hp hw.R hw.H hw.A hw.C) hx) ?_
  have hch := product_line hz h.R h.H
  have hmul := mul_le_mul_of_nonneg_left hch hx
  simp only [numerator,Ends.eval,line] at hmul ⊢
  linarith only [hmul]

end Band

end Sharp.Windows.StripDP.Kernel
