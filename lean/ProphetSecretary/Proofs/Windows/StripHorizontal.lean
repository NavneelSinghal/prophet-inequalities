module

public import ProphetSecretary.Proofs.Windows.StripDP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Horizontal interpolation for the sparse window DP. The controls in a
row store A and B·F. Across a probability strip we interpolate A and
(1−x)·B·F quadratically. Across a time block we interpolate A and B·F
quadratically, using twice the usual middle Bernstein control as in
tools/window_strip_dp.cpp. -/

@[expose] public section
noncomputable section
open Set
namespace Sharp.Windows.StripDP

def line (u a b : ℝ) := (1-u)*a + u*b

def quad (u a b c : ℝ) := (1-u)^2*a + 2*(1-u)*u*b + u^2*c

variable {u v t x y z : ℝ}

theorem line_nonneg (hu : u ∈ Icc (0:ℝ) 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ line u a b :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) ha) (mul_nonneg hu.1 hb)

theorem quad_nonneg (hu : u ∈ Icc (0:ℝ) 1) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ quad u a b c :=
  add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) ha)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hu.2)) hu.1) hb))
      (mul_nonneg (sq_nonneg _) hc)

theorem quad_mono (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u ≤ v)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    quad u a b c ≤ quad v a b c := by
  have hp := mul_nonneg (sub_nonneg.mpr huv) (add_nonneg
    (mul_nonneg (add_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hv.2)) (sub_nonneg.mpr hab))
    (mul_nonneg (add_nonneg hu.1 hv.1) (sub_nonneg.mpr hbc)))
  unfold quad
  linarith only [hp]

structure Point where
  A : ℝ
  H : ℝ

def Point.D (p : Point) (x : ℝ) := p.A - (1-x)*p.H

/-- Two comparisons for a move from probability x to probability y. -/
def Next (x y : ℝ) (p q : Point) :=
  p.A - (y-x)*p.H ≤ q.A ∧ p.D x ≤ q.D y

/-- The extra right-end check is used on genuine probability intervals,
but not on a single grid step. -/
def Pair (x y : ℝ) (p q : Point) :=
  Next x y p q ∧ p.A ≤ q.A + (y-x)*q.H

variable {p q r s w : Point}

theorem Next.trans (hp : Next x y p q) (hq : Next y z q r)
    (hyz : y ≤ z) (hz : z ≤ 1) : Next x z p r := by
  refine ⟨?_,hp.2.trans hq.2⟩
  have he := hp.2
  unfold Point.D at he
  rcases le_total p.H q.H with h|h
  · linarith only [he,hq.1,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hz)]
  · linarith only [hp.1,hq.1,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hyz)]

/-- Interpolation on the probability axis. H need not itself be polynomial. -/
def Blend (x y z u t : ℝ) (p q r s : Point) :=
  t = line u x z ∧ s.A = quad u p.A q.A r.A ∧
  (1-t)*s.H = quad u ((1-x)*p.H) ((1-y)*q.H) ((1-z)*r.H)

theorem Blend.dist (hb : Blend x y z u t p q r s) :
    s.D t = quad u (p.D x) (q.D y) (r.D z) := by
  unfold Point.D
  rw [hb.2.1,hb.2.2]
  unfold quad
  ring

/-- After taking the difference in A and dividing out v−u, the remaining
expression is affine in v. The extra checks on each pair control the middle
Bernstein coefficients in u at both v=u and v=1. -/
private def gap (x y z u v : ℝ) (p q r : Point) :=
  (1-line u x z)*((2-u-v)*(q.A-p.A)+(u+v)*(r.A-q.A)) +
  (z-x)*quad u ((1-x)*p.H) ((1-y)*q.H) ((1-z)*r.H)

private theorem gap_pos (hp : Pair x y p q) (hq : Pair y z q r)
    (hm : y = (x+z)/2) (hx : x ≤ z) (hz : z ≤ 1)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc u 1) :
    0 ≤ gap x y z u v p q r := by
  have hyz : y ≤ z := by linarith
  have a : 0 ≤ q.A-p.A+(y-x)*p.H := by linarith only [hp.1.1]
  have b : 0 ≤ q.A-p.A+(y-x)*q.H := by linarith only [hp.2]
  have c : 0 ≤ r.A-q.A+(z-y)*q.H := by linarith only [hq.1.1]
  have d : 0 ≤ r.A-q.A+(z-y)*r.H := by linarith only [hq.2]
  have e : 0 ≤ r.A-p.A+(z-x)*p.H := by linarith only [(hp.1.trans hq.1 hyz hz).1]
  have f := sub_nonneg.mpr hz
  have g := sub_nonneg.mpr (hx.trans hz)
  have last := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) f) d
  have h0 : 0 ≤ gap x y z u u p q r := by
    have H := quad_nonneg hu (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) g) a)
      (add_nonneg (mul_nonneg f b) (mul_nonneg g c)) last
    subst y
    unfold gap line quad
    unfold quad at H
    linarith only [H]
  have h1 : 0 ≤ gap x y z u 1 p q r := by
    have H := quad_nonneg hu (mul_nonneg g e)
      (add_nonneg (mul_nonneg (show (0:ℝ) ≤ 1/2 by norm_num)
        (mul_nonneg f (add_nonneg b c))) (mul_nonneg g c)) last
    subst y
    unfold gap line quad
    unfold quad at H
    linarith only [H]
  rcases hu.2.eq_or_lt with he|hl
  · rw [hv.2.antisymm (he ▸ hv.1)]
    exact h1
  have H := add_nonneg (mul_nonneg (sub_nonneg.mpr hv.2) h0)
    (mul_nonneg (sub_nonneg.mpr hv.1) h1)
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hl)
  unfold gap at H ⊢
  linarith only [H]

theorem probability {a b : ℝ} (hp : Pair x y p q) (hq : Pair y z q r)
    (hm : y = (x+z)/2) (hx : x ≤ z) (hz : z ≤ 1)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u ≤ v)
    (ha : a < 1) (hs : Blend x y z u a p q r s) (hw : Blend x y z v b p q r w) :
    Next a b s w := by
  refine ⟨?_,?_⟩
  · have hh := mul_nonneg (sub_nonneg.mpr huv) (gap_pos hp hq hm hx hz hu ⟨huv,hv.2⟩)
    apply le_of_mul_le_mul_left _ (sub_pos.mpr ha)
    rw [mul_sub,mul_left_comm (1-a) (b-a),hs.2.2,hs.2.1,hw.2.1,hs.1,hw.1]
    unfold gap line quad at hh
    unfold line quad
    linarith only [hh]
  · rw [hs.dist,hw.dist]
    exact quad_mono hu hv huv hp.1.2 hq.1.2

end Sharp.Windows.StripDP
