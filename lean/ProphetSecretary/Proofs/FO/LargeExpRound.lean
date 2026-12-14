module

public import ProphetSecretary.Proofs.FO.LargeExpTaylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Rounding each term and each squaring outwards,
free-order/supplement/large.py:55–58 and 65–69. -/

@[expose] public section
noncomputable section
open Real
namespace Sharp.FO.Large.ExpMinus

theorem scale_pos : 0 < (scale:ℝ) := by unfold scale; positivity

theorem div_bounds {a b d : ℕ} (hd : 0 < d) {x : ℝ} (hl : (a:ℝ) ≤ x*d) (hu : x*d ≤ b) :
    ((a/d:ℕ):ℝ) ≤ x ∧ x ≤ (ceilDiv b d:ℝ) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  constructor
  · apply le_of_mul_le_mul_right _ hd'
    exact le_trans (by exact_mod_cast Nat.div_mul_le_self a d) hl
  · apply le_of_mul_le_mul_right _ hd'
    refine le_trans hu ?_
    have hh := Nat.lt_div_mul_add (a := b+d-1) hd
    have hc : b ≤ ceilDiv b d*d := by unfold ceilDiv; omega
    exact_mod_cast hc

theorem term_round {num den lo hi n : ℕ} (hd : 0 < den)
    (hl : (lo:ℝ) ≤ scale * term n (num/den : ℝ))
    (hu : scale * term n (num/den : ℝ) ≤ hi) :
    ((lo*num/(den*(n+1)):ℕ):ℝ) ≤ scale * term (n+1) (num/den : ℝ) ∧
    scale * term (n+1) (num/den : ℝ) ≤ (ceilDiv (hi*num) (den*(n+1)):ℝ) := by
  have he : scale * term (n+1) (num/den : ℝ) * ((den*(n+1):ℕ):ℝ) =
      scale * term n (num/den : ℝ) * num := by
    rw [term_next]
    push_cast
    have hd' : 0 < (den:ℝ) := by exact_mod_cast hd
    field_simp
  apply div_bounds (by positivity)
  · rw [he, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hl (by positivity)
  · rw [he, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hu (by positivity)

/-- Each step doubles the argument of the exponential. -/
theorem square_sound {s : ℕ} (hs : 0 < s) (eLo eHi n l u : ℕ) {x : ℝ}
    (hl : (l:ℝ) ≤ s*exp x) (hu : s*exp x ≤ u)
    (h : square s eLo eHi n l u = true) :
    (eLo:ℝ) ≤ s*exp (2^n*x) ∧ s*exp (2^n*x) ≤ eHi := by
  induction n generalizing l u x with
  | zero =>
    change (Nat.ble eLo l && Nat.ble u eHi) = true at h
    rw [Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at h
    rw [pow_zero,one_mul]
    exact ⟨le_trans (by exact_mod_cast h.1) hl,le_trans hu (by exact_mod_cast h.2)⟩
  | succ n ih =>
    change square s eLo eHi n (l*l/s) (ceilDiv (u*u) s) = true at h
    have he : s*exp (x+x)*(s:ℝ) = s*exp x*(s*exp x) := by
      rw [exp_add]
      ring
    have hb := div_bounds (a := l*l) (b := u*u) (d := s) (x := s*exp (x+x))
      hs (by
        rw [he, Nat.cast_mul]
        exact mul_self_le_mul_self (by positivity) hl) (by
        rw [he, Nat.cast_mul]
        exact mul_self_le_mul_self (by positivity) hu)
    rw [show (2:ℝ)^(n+1)*x = 2^n*(x+x) by rw [pow_succ]; ring]
    exact ih (l*l/s) (ceilDiv (u*u) s) (x := x+x) hb.1 hb.2 h

end Sharp.FO.Large.ExpMinus
