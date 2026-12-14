module

public import ProphetSecretary.Proofs.Windows.StripNatControlLink
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Interpolate a probability interval using its left, middle and right
controls. Keep the actual endpoint factors, including at probability one. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.NatControl
open Set Integer

def interior (x y z u w : ℝ) (p q r : Column) : Column where
  top := quad u p.top q.top r.top
  tail := quad u p.tail q.tail r.tail
  curv := quad u p.curv q.curv r.curv
  f := quad u ((1-x)*p.f) ((1-y)*q.f) ((1-z)*r.f) / (1-w)
  g := quad u ((1-x)*p.g) ((1-y)*q.g) ((1-z)*r.g) / (1-w)

def sample (x y z w : ℝ) (p q r : Column) :=
  if w = x then p else if w = z then r else interior x y z ((w-x)/(z-x)) w p q r

variable {x y z w : ℝ}

theorem coord (hxz : x < z) (hw : w ∈ Icc x z) :
    (w-x)/(z-x) ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (sub_nonneg.mpr hw.1) (sub_nonneg.mpr hxz.le),
    (div_le_one (sub_pos.mpr hxz)).mpr (sub_le_sub_right hw.2 _)⟩

theorem spatial (hxz : x < z) (hz : z ≤ 1) (hw : w ∈ Icc x z) (y : ℝ) (p q r : Column) :
    Spatial x y z ((w-x)/(z-x)) w p q r (sample x y z w p q r) := by
  have he : w = line ((w-x)/(z-x)) x z := by
    unfold line
    field_simp [sub_ne_zero.mpr hxz.ne']
    ring
  unfold sample
  split
  next h =>
    subst w
    exact ⟨he,by simp [quad],by simp [quad],by simp [quad],by simp [quad],by simp [quad]⟩
  next =>
    split
    next h =>
      subst w
      have hh := sub_ne_zero.mpr hxz.ne'
      exact ⟨he,by simp [quad,hh],by simp [quad,hh],by simp [quad,hh],
        by simp [quad,hh],by simp [quad,hh]⟩
    next h =>
      have hn := sub_ne_zero.mpr ((lt_of_le_of_ne hw.2 h).trans_le hz).ne'
      exact ⟨he,rfl,rfl,rfl,mul_div_cancel₀ _ hn,mul_div_cancel₀ _ hn⟩

namespace Band
variable {b : Band} {k : ℕ}

structure Triple (b : Band) (k : ℕ) : Prop where
  start : 1 ≤ k
  stop : k+2 ≤ b.n
  mid : b.knot (k+1) * 2 = b.knot k + b.knot (k+2)
  first : b.right (k+1) = 1
  second : b.right (k+2) = 1

def atProb (b : Band) (k : ℕ) (w : ℝ) :=
  sample (b.pos k) (b.pos (k+1)) (b.pos (k+2)) w
    (b.column k) (b.column (k+1)) (b.column (k+2))

def chargeAt (b : Band) (k : ℕ) (w : ℝ) :=
  Fee.blend ((w-b.pos k)/(b.pos (k+2)-b.pos k)) (b.fee k) (b.fee (k+1)) (b.fee (k+2))

theorem Triple.bounds (h : Triple b k) (v : b.Valid) :
    b.pos k < b.pos (k+2) ∧ b.pos (k+2) ≤ 1 ∧ b.pos (k+1) = (b.pos k+b.pos (k+2))/2 := by
  have ha := (v.order (k+1) (by omega) (by have := h.stop; omega)).1
  have hb := v.order (k+2) (by omega) h.stop
  have h₁ : b.knot k < b.knot (k+2) := lt_trans ha hb.1
  have h₂ : (b.knot (k+2):ℝ) ≤ 2000 := by exact_mod_cast hb.2.1
  have h₃ : (b.knot (k+1):ℝ)*2 = b.knot k + (b.knot (k+2):ℝ) := by exact_mod_cast h.mid
  have h₄ : (b.knot k:ℝ) < b.knot (k+2) := by exact_mod_cast h₁
  simp only [pos,Integer.prob,Int.cast_natCast]
  exact ⟨by linarith only [h₄],by linarith only [h₂],by linarith only [h₃]⟩

theorem Triple.checked (h : Triple b k) (v : b.Valid)
    (hw : w ∈ Icc (b.pos k) (b.pos (k+2))) :
    Checked b.s (weight b.B) w (b.atProb k w) (b.chargeAt k w) := by
  obtain ⟨hlt,hle,_⟩ := h.bounds v
  have := h.start
  have := h.stop
  exact .inside (v.down k h.start (by omega)) (v.down (k+1) (by omega) (by omega))
    (v.down (k+2) (by omega) h.stop) (coord hlt hw) (spatial hlt hle hw _ _ _ _)

variable {a : Test} {A F : Table} {i j : ℕ} {t : ℝ}

theorem Triple.across (h : Triple b k) (v : b.Valid)
    (ht : t ∈ Icc (0:ℝ) 1) (hs : b.s = 1 → t = 1)
    (hb : a.earlier i = line t (weight b.h) (weight b.l))
    (hu : b.pos k ≤ a.u j) (hv : a.u (j+1) ≤ b.pos (k+2))
    (hp : point a A F i j = (b.atProb k (a.u j)).eval (a.earlier i) t)
    (hq : point a A F i (j+1) = (b.atProb k (a.u (j+1))).eval (a.earlier i) t) :
    Across a A F i j := by
  obtain ⟨hlt,hle,hm⟩ := h.bounds v
  have hstep : a.u j ≤ a.u (j+1) := div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Nat.le_succ j)) (Nat.cast_nonneg _)
  have h₁ := v.across (k+1) (by omega) (by have := h.stop; omega) t hs
  have h₂ := v.across (k+2) (by omega) h.stop t hs
  rw [h.first] at h₁
  rw [h.second] at h₂
  have hj : a.u j ∈ Icc (b.pos k) (b.pos (k+2)) := ⟨hu,hstep.trans hv⟩
  have hj' : a.u (j+1) ∈ Icc (b.pos k) (b.pos (k+2)) := ⟨hu.trans hstep,hv⟩
  exact .strip ht hb h₁ h₂ hm hlt.le hle (coord hlt hj) (coord hlt hj')
    (div_le_div_of_nonneg_right (sub_le_sub_right hstep _) (sub_nonneg.mpr hlt.le))
    (spatial hlt hle hj _ _ _ _) (spatial hlt hle hj' _ _ _ _) hp hq

end Band
end Sharp.Windows.StripDP.NatControl
