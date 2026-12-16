module

public import ProphetSecretary.Proofs.IID.CellOnline
public import ProphetSecretary.Proofs.IID.CellProphet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal

namespace Sharp.IID
open Cell
open Sharp.IID.Finite
open scoped Ranked

/-- ps/finite-poisson-comparison.tex, Proposition prop:reverse.
The first factor of f comes from the pending-offer recursion, the second
from the tail of the first ordinary arrival in each of the other cells. -/
theorem poisson_to_finite_verified
    (bellman : ∀ I : Ranked,
      I.equations I.V I.W ∧
      (∀ v w, I.equations v w → EqOn v I.V (Icc 0 1) ∧ EqOn w I.W (Icc 0 1)) ∧
      (∀ s ∈ Ioc (0:ℝ) 1, HasDerivWithinAt I.W
        (s * (∫ z, pos (I.x z-I.U s) ∂I.ranks) + max I.d (I.V s)) (Icc 0 1) s) ∧
      Tendsto I.U (𝓝[>] 0) (𝓝 I.d) ∧ I.game.V = I.U 1 ∧
      I.game.Legal I.threshold ∧ I.game.value I.threshold = I.game.V ∧
      (∀ v w, v ∈ Ioo 0 I.rate → w ∈ Ioo 0 I.rate → v ≤ w →
        ∀ z, z ≤ I.x w → z ≤ I.x v))
    (I : Ranked) (n : ℕ) (hn : 1 ≤ n) :
    (n:ℝ)/(n+1) * f (I.rate/(n+1))^2 * cn n ≤ I.ratio := by
  let t := 1/((n:ℝ)+1)
  have ht : 0 < t := by unfold t; positivity
  have he : ((n:ℝ)+1)*t = 1 := by unfold t; field_simp
  have hnt : (n:ℝ)*t ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ht.le).trans he.le
  have hf := Cell.f_pos (mul_pos I.hr ht)
  have hp := prophet_bound I n ht hnt
  have hp' : 0 < prophet (anchored n I.d (law I t)) :=
    lt_of_lt_of_le (mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr hn) ht) hf) I.prophet_pos) hp
  have h₁ := (mul_le_mul_of_nonneg_left hp (cn_nonneg n)).trans
    (cn_le n I.hd (offer_law I ht) hp')
  have h₂ := online_bound I (bellman I).1 ht (bellman I).2.2.2.2.1 n he
  apply (le_div_iff₀ I.prophet_pos).mpr
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h₁ hf.le).trans h₂)
  rw [show I.rate / (n+1) = I.rate*t by simp [t,div_eq_mul_inv],
    show (n:ℝ) / (n+1) = n*t by simp [t,div_eq_mul_inv]]
  ring

end Sharp.IID
