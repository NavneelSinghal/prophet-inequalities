module

public import ProphetSecretary.Proofs.IID.UpperProphet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
open Real Set MeasureTheory

namespace Sharp.IID.Upper

/-- On either side of an approximate cutoff, monotonicity bounds the pointwise
loss from using that cutoff by ε. The two interval lengths sum to one. -/
theorem stop_loss_cut {Q : ℝ → ℝ} (hc : Continuous Q) (hm : MonotoneOn Q (Icc 0 1))
    {s y z ε : ℝ} (hs : 0 ≤ s) (hz : z ∈ Icc 0 1) (he : 0 ≤ ε)
    (hl : z = 0 ∨ s*Q z-y ≤ ε) (hr : z = 1 ∨ y-s*Q z ≤ ε) :
    (∫ x in (0:ℝ)..1, pos (s*Q x-y)) ≤ (∫ x in z..1, s*Q x-y) + ε := by
  let g (x : ℝ) := s*Q x-y
  have hg : Continuous g := (continuous_const.mul hc).sub continuous_const
  have hp : Continuous (fun x => pos (g x)) := hg.sup continuous_const
  have left : (∫ x in (0:ℝ)..z, pos (g x)) ≤ z*ε := by
    rcases hl with h | h
    · simp [h]
    refine le_trans (b := ∫ _ in (0:ℝ)..z, ε) ?_ (by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero])
    apply intervalIntegral.integral_mono_on hz.1 (hp.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
    intro x hx
    refine max_le (le_trans ?_ h) he
    exact sub_le_sub (mul_le_mul_of_nonneg_left
      (hm ⟨hx.1, hx.2.trans hz.2⟩ hz hx.2) hs) le_rfl
  have right : (∫ x in z..1, pos (g x)) ≤ (∫ x in z..1, g x) + (1-z)*ε := by
    rcases hr with h | h
    · simp [h]
    have hb : (∫ x in z..1, pos (g x)) ≤ ∫ x in z..1, g x + ε := by
      apply intervalIntegral.integral_mono_on hz.2 (hp.intervalIntegrable _ _)
        ((hg.add continuous_const).intervalIntegrable _ _)
      intro x hx
      refine max_le (le_add_of_nonneg_right he) ?_
      have hx' := mul_le_mul_of_nonneg_left (hm hz ⟨hz.1.trans hx.1,hx.2⟩ hx.1) hs
      change 0 ≤ s*Q x-y + ε
      linarith only [h,hx']
    rw [intervalIntegral.integral_add (hg.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,
      smul_eq_mul] at hb
    exact hb
  have h := add_le_add left right
  rw [intervalIntegral.integral_add_adjacent_intervals (hp.intervalIntegrable _ _)
    (hp.intervalIntegrable _ _)] at h
  convert h using 1
  change (∫ x in z..1, g x) + ε = _
  ring

/-- Numerators of the antiderivative coefficients, starting with x^(j+1).
The common denominator M covers all indices up to 68. -/
def primitiveAux : ℕ → Coeffs → Coeffs
  | _, [] => []
  | j, c::f => (c * (↑(M / (j+1)) : ℤ)) :: primitiveAux (j+1) f

def primitive (f : Coeffs) := 0 :: primitiveAux 0 f

private theorem primitiveAux_spec (f : Coeffs) (z : ℝ) (j : ℕ) (hj : j + f.length ≤ 68) :
    z^(j+1) * val (primitiveAux j f) z = M * ∫ x in (0:ℝ)..z, x^j * val f x := by
  induction f generalizing j with
  | nil => simp [primitiveAux,val]
  | cons c f ih =>
    rw [List.length_cons] at hj
    have he (x : ℝ) : x^j * val (c::f) x = x^j * c + x^(j+1) * val f x := by
      rw [val,pow_succ]; ring
    simp_rw [he]
    rw [intervalIntegral.integral_add (f := fun x : ℝ => x^j*c) (g := fun x => x^(j+1)*val f x)
      (((continuous_id.pow j).mul continuous_const).intervalIntegrable _ _)
      (((continuous_id.pow (j+1)).mul (val_cont _)).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, integral_pow, zero_pow (by omega : j+1 ≠ 0),
      mul_add (M:ℝ), ← ih _ (by omega), primitiveAux, val,
      Int.cast_mul, Int.cast_natCast, Nat.cast_div_charZero
        (show j+1 ∣ M from Nat.dvd_factorial (by omega) (by omega)),
      Nat.cast_add, Nat.cast_one, pow_succ z (j+1)]
    ring

theorem piece_primitive (f : Coeffs) (z : ℝ) (hf : f.length ≤ 68) :
    (∫ x in (0:ℝ)..z, piece f x) = val (primitive f) z / ((M:ℝ)*base) := by
  have h := primitiveAux_spec f z 0 (by omega)
  simp only [pow_zero, one_mul, zero_add, pow_one] at h
  unfold piece
  rw [intervalIntegral.integral_div, primitive, val, Int.cast_zero, zero_add, h,
    mul_div_mul_left _ _ M_pos.ne']

end Sharp.IID.Upper
