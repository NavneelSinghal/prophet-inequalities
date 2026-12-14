module

public import ProphetSecretary.Proofs.Witness.Certificate
public import ProphetSecretary.Proofs.Witness.PNum
import Mathlib.Tactic.Linarith

@[expose] public section
open Sharp.IID.Finite

namespace Sharp.PS.Witness

/-- Use a slightly looser upper bound than witness.cpp. The polynomial
certificate covers all of its rounding errors, and this much slack still
leaves more than 5·10⁻⁹ in the final cross multiplication in original units. -/
theorem online_num : U μ d n ≤ 1440685047000000000 := by
  have h := Certificate.final_state (by norm_num [Holds,v,u,d,S])
  have hw := h.2
  norm_num [n,S] at hw
  refine (online_le n).2.trans ?_
  unfold n
  linarith

/-- The finite example of Appendix E, independent of the companion's
high-precision calculation. -/
theorem bound : C < 0.72263539 := by
  have hc : C ≤ cn n := by
    refine csInf_le ⟨0, ?_⟩ ⟨n, by decide, rfl⟩
    rintro _ ⟨i,_,rfl⟩
    exact cn_nonneg i
  have hp : 0 < prophet (anchored n d μ) := by
    rw [prophet_eq _ hd offer]
    exact lt_of_lt_of_le (by norm_num) prophet_num
  have hu := (cn_le n hd offer hp).trans online_num
  rw [prophet_eq _ hd offer] at hu
  apply lt_of_le_of_lt hc
  apply lt_of_mul_lt_mul_right _ (le_trans (by norm_num) prophet_num)
  linarith only [hu, prophet_num]

end Sharp.PS.Witness
