module

public import ProphetSecretary.Proofs.FO.LargeExpCode
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The consecutive Taylor sums used in free-order/supplement/large.py:50–64.
The error at zero vanishes, and the derivative of each error is the
negative of the preceding error. This gives opposite signs at odd
and even degrees on the whole nonnegative half-line. -/

@[expose] public section
noncomputable section
open Real Set
namespace Sharp.FO.Large.ExpMinus

def term (n : ℕ) (x : ℝ) := x^n / (n.factorial:ℝ)

def poly : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, x => poly n x + term (n+1) (-x)

theorem term_next (n : ℕ) (x : ℝ) :
    term (n+1) x = term n x * x / (n+1:ℝ) := by
  unfold term
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  field_simp

theorem poly_pair (m : ℕ) (x : ℝ) :
    poly (2*(m+1)) x = poly (2*m) x - term (2*m+1) x + term (2*(m+1)) x := by
  rw [show 2*(m+1) = 2*m+1+1 by omega, poly, poly]
  have ho : Odd (2*m+1) := ⟨m,rfl⟩
  have he : Even (2*m+1+1) := by rw [show 2*m+1+1 = 2*(m+1) by omega]; exact even_two_mul _
  unfold term
  rw [ho.neg_pow, he.neg_pow, neg_div, sub_eq_add_neg]

private theorem term_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => term (n+1) (-y)) (-term n (-x)) x := by
  unfold term
  convert (((hasDerivAt_id' x).fun_neg.fun_pow (n+1)).div_const ((n+1).factorial : ℝ)) using 1
  rw [Nat.factorial_succ, Nat.add_sub_cancel]
  push_cast
  field_simp

private theorem poly_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (poly (n+1)) (-poly n x) x := by
  induction n with
  | zero =>
    have hh := (hasDerivAt_const x (1:ℝ)).fun_add (term_deriv 0 x)
    change HasDerivAt (fun y => 1 + term 1 (-y)) (-1) x
    simpa [term] using hh
  | succ n ih =>
    have hh := ih.fun_add (term_deriv (n+1) x)
    rw [← neg_add] at hh
    exact hh

private def rem (n : ℕ) (x : ℝ) := poly n x - exp (-x)

private theorem rem_zero (n : ℕ) : rem n 0 = 0 := by
  have hh : poly n 0 = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [poly,term,ih]
  simp [rem,hh]

private theorem rem_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (rem (n+1)) (-rem n x) x := by
  unfold rem
  convert (poly_deriv n x).fun_sub ((hasDerivAt_id' x).fun_neg.exp) using 1
  ring

private theorem rem_le {n : ℕ} (h : ∀ x ≥ 0, 0 ≤ rem n x) :
    ∀ x ≥ 0, rem (n+1) x ≤ 0 := by
  have hm := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0:ℝ))
    (f' := fun x => -rem n x)
    (fun x _ => (rem_deriv n x).continuousAt.continuousWithinAt)
    (fun x _ => (rem_deriv n x).hasDerivWithinAt)
    (fun x hx => neg_nonpos.mpr (h x (interior_subset hx)))
  exact fun _ hx => (hm (mem_Ici.mpr le_rfl) hx hx).trans_eq (rem_zero _)

private theorem rem_ge {n : ℕ} (h : ∀ x ≥ 0, rem n x ≤ 0) :
    ∀ x ≥ 0, 0 ≤ rem (n+1) x := by
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0:ℝ))
    (f' := fun x => -rem n x)
    (fun x _ => (rem_deriv n x).continuousAt.continuousWithinAt)
    (fun x _ => (rem_deriv n x).hasDerivWithinAt)
    (fun x hx => neg_nonneg.mpr (h x (interior_subset hx)))
  exact fun _ hx => (rem_zero _).ge.trans (hm (mem_Ici.mpr le_rfl) hx hx)

private theorem even_ge (m : ℕ) : ∀ x ≥ 0, 0 ≤ rem (2*m) x := by
  induction m with
  | zero =>
    intro x hx
    exact sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hx))
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega]
    exact rem_ge (rem_le ih)

/-- Degree 23 below and degree 24 above. Removing the final term
from the even sum matches the delayed lower sum in the checker. -/
theorem bounds {x : ℝ} (hx : 0 ≤ x) :
    poly (2*12) x - term (2*12) x ≤ exp (-x) ∧ exp (-x) ≤ poly (2*12) x := by
  refine ⟨?_, sub_nonneg.mp (even_ge 12 x hx)⟩
  have hh : poly 23 x ≤ exp (-x) := sub_nonpos.mp (rem_le (even_ge 11) x hx)
  have he : poly (2*12) x = poly 23 x + term (2*12) (-x) := rfl
  rw [he, show term (2*12) (-x) = term (2*12) x by unfold term; rw [(even_two_mul 12).neg_pow],
    add_sub_cancel_right]
  exact hh

end Sharp.FO.Large.ExpMinus
