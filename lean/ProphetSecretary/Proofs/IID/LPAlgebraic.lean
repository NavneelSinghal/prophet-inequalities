module

public import ProphetSecretary.Proofs.IID.LPSigns
public import ProphetSecretary.Proofs.IID.Algebraic

/-! ps/finite-horizons.tex, “Rational linear programs and algebraicity”.
Algebraicity and the complete conclusion of Proposition prop:lp. -/

@[expose] public section
noncomputable section

namespace Sharp.IID.Finite

/-- The attained objective is a coordinate maximum on a rational
polynomial sign condition. A transcendental value would be interior to
the projection of this condition and therefore could not be maximal. -/
theorem cn_algebraic (n : ℕ) (hn : 1 ≤ n) : IsAlgebraic ℚ (cn n) := by
  obtain ⟨x,s,he,h⟩ := Discrete.optimum_signs n hn
  have ha := algebraic_sign_optimum x none s h
  rw [he] at ha
  simpa using ha.inv

theorem finite_dimensional (n K : ℕ) (hn : 1 ≤ n) (hK : 1 ≤ K) :
    Ω n K ≤ (cn n)⁻¹ ∧ (cn n)⁻¹ ≤ Ω n K + (n:ℝ)/K ∧ IsAlgebraic ℚ (cn n) :=
  ⟨omega_le_inv n K hn hK, inv_le_omega_add n K hn hK, cn_algebraic n hn⟩

end Sharp.IID.Finite
