module

public import ProphetSecretary.Proofs.Prices.Chords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Convex upper bounds for the loss in each price segment. The left
segment uses the error term alone in place of its minimum with the
other upper bound. This preserves convexity across the segment. -/
@[expose] public section
open Real Set
namespace Sharp.Prices.Cert

variable {b : Box} {s : State} {u : Data}

theorem Box.Contains.den_pos (hb : b.Contains u) : 0 < val b.den := by
  have hq : 0 < b.q := Nat.sub_pos_of_lt
    (hb.cap.trans_lt (by decide : Wmax < S))
  have hr : 0 < root b.q := Nat.sqrt_pos.mpr (Nat.mul_pos S_nat hq)
  rw [val_pos, Box.den, dn]
  exact Nat.div_pos ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ hr)) S_nat

private theorem interpolate_le {t r s x y : ℝ} (ht : t ∈ Icc 0 1) (hx : r ≤ x) (hy : s ≤ y) :
    line r s t ≤ line x y t :=
  add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hy ht.1)

private theorem interpolate_nn {t x y : ℝ} (ht : t ∈ Icc 0 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ line x y t :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx) (mul_nonneg ht.1 hy)

private theorem interpolate_pos {t : ℝ} (ht : t ∈ Icc 0 1) (x y : ℝ) :
    pos (line x y t) ≤ line (pos x) (pos y) t :=
  max_le (interpolate_le ht (le_max_left _ _) (le_max_left _ _))
    (interpolate_nn ht (le_max_right _ _) (le_max_right _ _))

private noncomputable def first (A L N V a x σ : ℝ) :=
  L*pos (A-x/2-σ) + N + L^2/2*pos ((V-a)/4-σ)

private theorem first_line {t L : ℝ} (ht : t ∈ Icc 0 1) (hl : 0 ≤ L)
    (A N V a x y σ τ : ℝ) :
    first A L N V a (line x y t) (line σ τ t) ≤
      line (first A L N V a x σ) (first A L N V a y τ) t := by
  unfold first
  rw [show A-line x y t/2-line σ τ t = line (A-x/2-σ) (A-y/2-τ) t by unfold line; ring,
    show (V-a)/4-line σ τ t = line ((V-a)/4-σ) ((V-a)/4-τ) t by unfold line; ring]
  refine le_trans (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left (interpolate_pos ht _ _) hl) le_rfl)
    (mul_le_mul_of_nonneg_left (interpolate_pos ht _ _) (div_nonneg (sq_nonneg _) zero_le_two))) ?_
  unfold line
  exact le_of_eq (by ring)

private theorem second_line {t L H : ℝ} (ht : t ∈ Icc 0 1) (hl : 0 ≤ L) (hh : 0 ≤ H)
    (A N σ τ : ℝ) :
    Grid.jump₂ A (line σ τ t) L N H ≤
      line (Grid.jump₂ A σ L N H) (Grid.jump₂ A τ L N H) t := by
  unfold Grid.jump₂
  rw [show A/2-H*line σ τ t = line (A/2-H*σ) (A/2-H*τ) t by unfold line; ring]
  refine le_trans (div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left (interpolate_pos ht _ _) hl) le_rfl) hh) ?_
  unfold line
  exact le_of_eq (by ring)

private theorem first_le (b : Box) (s : State) (x : ℕ) :
    first (val b.A) (val b.L) (val (s.K-dn b.ell b.a)) (val s.V) (val b.a) (val x)
      (val (b.clock s false x)) ≤ val (b.boundJ s false x) := by
  unfold first
  refine add_up (add_up (up_of le_rfl (pos_up (sub_up le_rfl (fl2 le_rfl)) le_rfl)
    (le_max_right _ _)) le_rfl) ?_
  rw [div_mul_eq_mul_div]
  exact ce2 (up_of (le_m2 _) (pos_up (ce4 (sub_up le_rfl le_rfl)) le_rfl) (le_max_right _ _))

private theorem second_le (hb : b.Contains u) (s : State) (x : ℕ) :
    Grid.jump₂ (val b.A) (val (b.clock s true x)) (val b.L) (val (s.K-dn b.ell b.a))
      (val b.den) ≤ val (b.boundJ s true x) := by
  unfold Grid.jump₂
  rw [mul_comm (val b.den)]
  exact hi_of (add_up (up_of le_rfl (pos_up (ce2 le_rfl) (dn_le _ _))
    (le_max_right _ _)) le_rfl) le_rfl hb.den_pos


theorem State.Bounds.jump_line (hs : s.Bounds u) (hb : b.Contains u) (h : u.ranges)
    (hc : u.scalars) {right : Bool} {x y : ℕ} {t v : ℝ} (ht : t ∈ Icc 0 1)
    (hx : line (val x) (val y) t ≤ v) (ha : if right then u.a < v else v ≤ u.a)
    (hσ : line (val (b.clock s right x)) (val (b.clock s right y)) t ≤ u.σ v) :
    u.denLoss v (u.σ v) ≤ line (val (b.boundJ s right x)) (val (b.boundJ s right y)) t := by
  cases right
  · have hj := Grid.jump_first h hc (show v ≤ u.a from ha) hx hb.a.2 hb.a.1 hσ
      (hb.rates h).2 (hs.rem hb h) hs.V
    refine hj.trans (le_trans ?_ ((first_line ht (nn b.L) _ _ _ _ _ _ _ _).trans
      (interpolate_le ht (first_le b s x) (first_le b s y))))
    exact add_le_add le_rfl (min_le_right _ _)
  · have hj := Grid.jump_second h hc (show u.a < v from ha) hb.a.2
      ⟨interpolate_nn ht (nn _) (nn _), hσ⟩ (hb.rates h).2 (hs.rem hb h)
      ⟨hb.den_pos,hb.den h⟩
    exact hj.trans ((second_line ht (nn _) (nn _) _ _ _ _).trans
      (interpolate_le ht (second_le hb s x) (second_le hb s y)))

end Sharp.Prices.Cert
