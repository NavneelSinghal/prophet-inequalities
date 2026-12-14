module

public import ProphetSecretary.Proofs.IID.MiddleTaylor
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp

/-! Product and quotient recurrences for the normalized Taylor coefficients
of the rank equations, also valid at the two ends of a step. -/

@[expose] public section
noncomputable section
open Real Set
open scoped ContDiff
namespace Sharp.IID.Middle

variable {I : Set ℝ} {f g : ℝ → ℝ} {x : ℝ}

theorem coeff_mul (hI : UniqueDiffOn ℝ I) (hf : ContDiffOn ℝ ∞ f I)
    (hg : ContDiffOn ℝ ∞ g I) (hx : x ∈ I) (n : ℕ) :
    coeff I (fun t => f t * g t) n x =
      ∑ i ∈ Finset.range (n+1), coeff I f i x * coeff I g (n-i) x := by
  change coeff I (f * g) n x = _
  unfold coeff
  rw [iteratedDerivWithin_mul hx hI ((hf x hx).of_le (by simp))
    ((hg x hx).of_le (by simp)), Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.cast_choose ℝ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
  field_simp

theorem coeff_div (hI : UniqueDiffOn ℝ I) (hf : ContDiffOn ℝ ∞ f I)
    (hg : ContDiffOn ℝ ∞ g I) (hn : ∀ t ∈ I, g t ≠ 0) (hx : x ∈ I) (n : ℕ) :
    coeff I (fun t => f t / g t) n x =
      (coeff I f n x - ∑ i ∈ Finset.range n,
        coeff I (fun t => f t / g t) i x * coeff I g (n-i) x) / g x := by
  have hd : ContDiffOn ℝ ∞ (fun t => f t / g t) I := hf.div hg hn
  have he : EqOn (fun t => f t / g t * g t) f I :=
    fun t ht => div_mul_cancel₀ _ (hn t ht)
  have hc : coeff I (fun t => f t / g t * g t) n x = coeff I f n x := by
    unfold coeff
    rw [iteratedDerivWithin_congr he hx]
  rw [coeff_mul hI hd hg hx, Finset.sum_range_succ, Nat.sub_self, coeff_zero] at hc
  rw [eq_div_iff (hn x hx), ← hc, add_sub_cancel_left]

end Sharp.IID.Middle
