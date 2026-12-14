module

public import ProphetSecretary.Proofs.IID.MiddleTaylor

/-! Shift the Taylor coefficients using a given differential equation. -/
@[expose] public section
noncomputable section
open Real Set
open scoped ContDiff
namespace Sharp.IID.Middle

theorem coeff_step {I : Set ℝ} {f g : ℝ → ℝ} {x : ℝ} (hI : UniqueDiffOn ℝ I)
    (hd : ∀ t ∈ I, HasDerivWithinAt f (g t) I t) (hx : x ∈ I) (n : ℕ) :
    coeff I f (n+1) x = coeff I g n x / (n+1 : ℕ) := by
  have he : EqOn (derivWithin f I) g I := fun t ht => (hd t ht).derivWithin (hI t ht)
  rw [coeff,coeff,iteratedDerivWithin_succ',iteratedDerivWithin_congr he hx,
    Nat.factorial_succ,Nat.cast_mul,mul_comm (↑(n+1 : ℕ) : ℝ),div_mul_eq_div_div]

end Sharp.IID.Middle
