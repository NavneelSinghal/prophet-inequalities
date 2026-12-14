module

public import ProphetSecretary.Proofs.FO.LargeExpRound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Soundness of the exp_minus test, free-order/supplement/large.py:50–69.
The lower sum is missing the current even term. At the end this gives
the degree-23 lower bound and the degree-24 upper bound. The seven
outward-rounded squarings restore the original argument. -/

@[expose] public section
open Real
namespace Sharp.FO.Large
namespace ExpMinus

theorem pairs_sound {num den eLo eHi : ℕ} (hd : 0 < den)
    (n m lo hi lp lm up um : ℕ) (hm : m+n = 12)
    (hl : (lo:ℝ) ≤ scale * term (2*m) (num/den : ℝ))
    (hu : scale * term (2*m) (num/den : ℝ) ≤ hi)
    (hlp : (lp:ℝ)-lm ≤ scale * (poly (2*m) (num/den : ℝ) - term (2*m) (num/den : ℝ)))
    (hup : scale * poly (2*m) (num/den : ℝ) ≤ (up:ℝ)-um)
    (h : pairs num den eLo eHi n m lo hi lp lm up um = true) :
    (eLo:ℝ) ≤ scale*exp (2^7*(-(num/den : ℝ))) ∧
      scale*exp (2^7*(-(num/den : ℝ))) ≤ eHi := by
  induction n generalizing m lo hi lp lm up um with
  | zero =>
    change (Nat.ble 1 (lp-lm) && Nat.ble (lp-lm) (up-um) &&
      square scale eLo eHi 7 (lp-lm) (up-um)) = true at h
    rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
    have hm' : m = 12 := by omega
    subst m
    have h₀ : lm ≤ lp := by omega
    have h₁ : um ≤ up := by omega
    have hb := bounds (x := (num/den:ℝ)) (by positivity)
    apply square_sound (s := scale) (by unfold scale; positivity) eLo eHi 7 (lp-lm) (up-um)
      (x := -(num/den:ℝ)) _ _ h.2
    · rw [Nat.cast_sub h₀]
      exact hlp.trans (mul_le_mul_of_nonneg_left hb.1 scale_pos.le)
    · rw [Nat.cast_sub h₁]
      exact (mul_le_mul_of_nonneg_left hb.2 scale_pos.le).trans hup
  | succ n ih =>
    let d := den*(2*m+1)
    let d' := d+den
    let ol := lo*num/d
    let oh := ceilDiv (hi*num) d
    let el := ol*num/d'
    let eh := ceilDiv (oh*num) d'
    have ho : (ol:ℝ) ≤ scale*term (2*m+1) (num/den:ℝ) ∧
        scale*term (2*m+1) (num/den:ℝ) ≤ oh := term_round hd hl hu
    have he : (el:ℝ) ≤ scale*term (2*(m+1)) (num/den:ℝ) ∧
        scale*term (2*(m+1)) (num/den:ℝ) ≤ eh := by
      have hh := term_round hd ho.1 ho.2
      rw [show 2*(m+1) = 2*m+1+1 by omega]
      rw [show den*(2*m+1+1) = d' by unfold d' d; ring] at hh
      exact hh
    refine ih (m+1) el eh (lp+lo) (lm+oh) (up+eh) (um+ol) (by omega) he.1 he.2 ?_ ?_ h
    · rw [Nat.cast_add, Nat.cast_add, poly_pair]
      linarith only [hlp,hl,ho.2]
    · rw [Nat.cast_add, Nat.cast_add, poly_pair]
      linarith only [hup,he.2,ho.1]

end ExpMinus

open ExpMinus

theorem expCheck_sound (dust z eLo eHi : ℕ) (h : expCheck dust z eLo eHi = true) :
    (eLo:ℝ)/scale ≤ Real.exp (-(dust:ℝ)/z) ∧ Real.exp (-(dust:ℝ)/z) ≤ (eHi:ℝ)/scale := by
  rw [expCheck, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  have hz : 0 < z := h.1.1
  have hd : 0 < 128*z := by positivity
  have hh := pairs_sound hd 12 0 scale scale 0 0 scale 0 (by decide)
    (by simp [term]) (by simp [term]) (by simp [poly,term]) (by simp [poly]) h.2
  have he : (2:ℝ)^7*(-((dust:ℝ)/((128*z:ℕ):ℝ))) = -(dust:ℝ)/z := by
    push_cast
    field_simp
    ring
  rw [he] at hh
  rw [div_le_iff₀ scale_pos, le_div_iff₀ scale_pos, mul_comm _ (scale:ℝ)]
  exact hh

end Sharp.FO.Large
