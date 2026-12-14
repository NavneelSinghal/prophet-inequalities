module

public import ProphetSecretary.Proofs.IID.MiddleTaylorStep
public import ProphetSecretary.Proofs.IID.MiddleTaylorMul

/-! The recurrence for the exponential follows by expanding the product
of the inner derivative and the exponential one order earlier. -/
@[expose] public section
noncomputable section
open Real Set
open scoped ContDiff
namespace Sharp.IID.Middle

theorem coeff_exp {I : Set ℝ} {f : ℝ → ℝ} {x : ℝ} (hI : UniqueDiffOn ℝ I)
    (hf : ContDiffOn ℝ ∞ f I) (hx : x ∈ I) (n : ℕ) :
    coeff I (fun t => exp (f t)) (n+1) x =
      (∑ i ∈ Finset.range (n+1), (i+1 : ℕ) * coeff I f (i+1) x *
        coeff I (fun t => exp (f t)) (n-i) x) / (n+1 : ℕ) := by
  have hd (t) (ht : t ∈ I) : HasDerivWithinAt f (derivWithin f I t) I t :=
    (hf.differentiableOn (by simp) t ht).hasDerivWithinAt
  have he (t) (ht : t ∈ I) : HasDerivWithinAt (fun t => exp (f t))
      (derivWithin f I t * exp (f t)) I t := by
    rw [mul_comm]
    exact (hd t ht).exp
  have hc : ContDiffOn ℝ ∞ (derivWithin f I) I := hf.derivWithin hI (by simp)
  rw [coeff_step hI he hx,coeff_mul hI hc hf.exp hx]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_step hI hd hx,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i))]

end Sharp.IID.Middle
