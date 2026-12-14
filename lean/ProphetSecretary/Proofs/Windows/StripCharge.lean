module

public import ProphetSecretary.Proofs.Windows.StripChargePrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! From the kernel and price controls to the charge hypothesis in
StripDP.Cell. The time lines for the two prices may have different
surcharges. The lower slope for Z and the bottom time supply the same
quadratic correction at both time endpoints, as in window_strip_dp.py. -/

@[expose] public section
noncomputable section
open Set
namespace Sharp.Windows.StripDP

variable {a : Test} {i j : ℕ} {D : Bool} {l h w m b z t u v : ℝ} {Z : Fn}

theorem Slope.zero (ha : a.valid) (hl : 0 ≤ l) (hh : h ≤ 1) : Slope a.p.Z 0 l h := by
  have H : Grid.Valid a := ⟨ha⟩
  have hsub : Icc l h ⊆ unit := Icc_subset_Icc hl hh
  intro x hx y hy hxy
  rw [zero_mul]
  exact sub_nonneg.mpr (H.Z_mono (hsub hx) (hsub hy) hxy)

theorem Slope.affine {c d : ℝ} (hm : m ≤ d) (he : ∀ t ∈ Icc l h, Z t = c+d*t) :
    Slope Z m l h := by
  intro x hx y hy hxy
  rw [he x hx,he y hy]
  linarith only [mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hxy)]

theorem Slope.join (hl : l ≤ w) (hh : w ≤ h) (hs : Slope Z m l w)
    (ht : Slope Z m w h) : Slope Z m l h := by
  intro x hx y hy hxy
  rcases le_total w x with hx'|hx'
  · exact ht x ⟨hx',hx.2⟩ y ⟨hx'.trans hxy,hy.2⟩ hxy
  rcases le_total y w with hy'|hy'
  · exact hs x ⟨hx.1,hx'⟩ y ⟨hy.1,hy'⟩ hxy
  have h₀ := hs x ⟨hx.1,hx'⟩ w ⟨hl,le_rfl⟩ hx'
  have h₁ := ht w ⟨le_rfl,hh⟩ y ⟨hy',hy.2⟩ hy'
  linarith only [h₀,h₁]

/-- A scalar affine function of the time index inside one block. -/
structure Ends where
  first : ℝ
  last : ℝ

def Ends.eval (p : Ends) (v : ℝ) := line v p.first p.last

def Ends.middle (p q : Ends) (extra : ℝ) : Ends :=
  ⟨(p.first+q.first)/2+extra,(p.last+q.last)/2+extra⟩

/-- A lower line is obtained by subtracting a uniform bound on the
excess of the true endpoint chord over the price. -/
theorem Ends.of_surcharge {p : Ends} (hv : v ∈ Icc (0:ℝ) 1) {δ : ℝ}
    (h₀ : p.first ≤ Grid.J a b w - δ) (h₁ : p.last ≤ Grid.J a z w - δ)
    (herr : line v (Grid.J a b w) (Grid.J a z w) - Grid.J a t w ≤ δ) :
    p.eval v ≤ Grid.J a t w := by
  unfold Ends.eval line
  unfold line at herr
  linarith only [herr,mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hv.2),
    mul_le_mul_of_nonneg_left h₁ hv.1]

def surface (u v : ℝ) (p q r : Ends) :=
  quad u (p.eval v) (q.eval v) (r.eval v)

variable {pl pr : Ends}

/-- On the rectangle [b,z] × [l,h], the argument of Z used in the
probability correction is in [b·(1−h), z·(1−l)]. -/
theorem strip_price (ha : a.valid) (ht : t ∈ unit)
    (hb : b ≤ t) (hz : t ≤ z) (hl : 0 ≤ l) (hh : h ≤ 1) (hlh : l ≤ h)
    (hu : u ∈ Icc (0:ℝ) 1) (hm : 0 ≤ m)
    (hs : Slope a.p.Z m (b*(1-h)) (z*(1-l)))
    (hp : pl.eval v ≤ Grid.J a t l) (hq : pr.eval v ≤ Grid.J a t h)
    {extra : ℝ} (he : extra ≤ m*b*(h-l)^2/4) :
    surface u v pl (pl.middle pr extra) pr ≤ Grid.J a t (line u l h) := by
  have hs' := hs.mono (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hh))
    (mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr (hlh.trans hh)))
  refine le_trans ?_ (price_quad ha ht hl hh hlh hu hm hb hs')
  have he' : (pl.middle pr extra).eval v =
      (pl.eval v+pr.eval v)/2+extra := by
    unfold Ends.middle Ends.eval line
    ring
  have hm' := add_le_add (div_le_div_of_nonneg_right (add_le_add hp hq)
    (show (0:ℝ) ≤ 2 by norm_num)) he
  have hpos := quad_nonneg hu (sub_nonneg.mpr hp) (sub_nonneg.mpr hm') (sub_nonneg.mpr hq)
  rw [surface,he']
  unfold quad at hpos ⊢
  linarith only [hpos]

/-- Rounding the control fee upward or taking a maximum at a shared knot
preserves the two inequalities. -/
def Pays (c : Fee) (k p : Ends) :=
  k.first-p.first ≤ c.first ∧ k.last-p.last ≤ c.last

theorem Pays.eval {c : Fee} {k p : Ends} (hc : Pays c k p) (hv : v ∈ Icc (0:ℝ) 1) :
    k.eval v-p.eval v ≤ line v c.first c.last := by
  unfold Ends.eval line
  linarith only [mul_le_mul_of_nonneg_left hc.1 (sub_nonneg.mpr hv.2),
    mul_le_mul_of_nonneg_left hc.2 hv.1]

def term (a : Test) (D : Bool) (i j : ℕ) :=
  if D ∧ a.t (i+1) ≤ a.star then 0 else a.u j*a.upperK i j

theorem term_active (h : ¬ (D ∧ a.t (i+1) ≤ a.star)) :
    term a D i j = a.u j*a.upperK i j := ite_eq_right h

theorem charge_knot (hj : 0 < j) (hv : v ∈ Icc (0:ℝ) 1)
    {c : Fee} {k p : Ends} (hk : term a D i j ≤ k.eval v)
    (hp : p.eval v ≤ Grid.J a (a.t i) (a.u j)) (hc : Pays c k p) :
    a.charge D i j ≤ line v c.first c.last := by
  simp only [Test.charge,ite_eq_right hj.ne']
  exact (sub_le_sub hk hp).trans (hc.eval hv)

theorem charge_inside (ha : a.valid) (hi : i < a.m) (hj : 0 < j)
    (hb : b ≤ a.t i) (hz : a.t i ≤ z) (hl : 0 ≤ l) (hh : h ≤ 1) (hlh : l ≤ h)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (hw : a.u j = line u l h)
    (hm : 0 ≤ m) (hs : Slope a.p.Z m (b*(1-h)) (z*(1-l)))
    (hp : pl.eval v ≤ Grid.J a (a.t i) l) (hq : pr.eval v ≤ Grid.J a (a.t i) h)
    {extra : ℝ} (he : extra ≤ m*b*(h-l)^2/4)
    {k₀ k₁ k₂ : Ends} {c d e : Fee} (hk : term a D i j ≤ surface u v k₀ k₁ k₂)
    (hc : Pays c k₀ pl) (hd : Pays d k₁ (pl.middle pr extra)) (hf : Pays e k₂ pr) :
    a.charge D i j ≤ line v (Fee.blend u c d e).first (Fee.blend u c d e).last := by
  have H : Grid.Valid a := ⟨ha⟩
  have hprice := strip_price ha (H.t_unit hi.le) hb hz hl hh hlh hu hm hs hp hq he
  rw [← hw] at hprice
  simp only [Test.charge,ite_eq_right hj.ne']
  refine (sub_le_sub hk hprice).trans ?_
  have hpos := quad_nonneg hu (sub_nonneg.mpr (hc.eval hv)) (sub_nonneg.mpr (hd.eval hv))
    (sub_nonneg.mpr (hf.eval hv))
  simp only [surface,Fee.blend,quad,line] at hpos ⊢
  linarith only [hpos]

end Sharp.Windows.StripDP
