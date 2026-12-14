module

public import ProphetSecretary.Proofs.Windows.StripBaseBudget
import Mathlib.Tactic.Linarith

/-! The integer total of the four costs in a row. The goal depends only
on the selected reward. All four units are billionths. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.Strip
open StripChord WeightsMesh StripDP

variable {p : Input} {r : Row} {L E y : ℕ → ℤ} {b t f d : ℤ}

def budgetOK (r : Row) (b t f d : ℤ) := decide
  (b+t+f+d ≤ if r.base then 999598300 else 999999115)

theorem integer_total (p : Input) (h : budgetOK r b t f d = true) :
    (b:ℝ)/S + (t:ℝ)/S + (f:ℝ)/S + (d:ℝ)/S ≤
      if (p.full r).g = 0.72 then 0.999598300 else 0.999999115 := by
  change _ ≤ if reward r.base = 0.72 then 0.999598300 else 0.999999115
  rw [← add_div,← add_div,← add_div]
  have hh := of_decide_eq_true h
  have he := (Int.cast_le (R := ℝ)).mpr hh
  cases hbase : r.base <;> norm_num [hbase,reward,S] at he ⊢ <;> linarith

theorem rowCosts (hc : Span (GridCost.cellOK p r L y) 0 4000)
    (hs : GridCost.subtotal y 4000 ≤ b*8000) (hl : GridCost.Logs L) (he : FeeCost.Logs E)
    (hf : FeeCost.check p E f = true) (h : budgetOK r b t f d = true)
    (ht : PrefixTest (p.full r) ((t:ℝ)/S))
    (ho : Controls (p.full r) false 0) (hd : Controls (p.full r) true ((d:ℝ)/S)) :
    RowCosts p r := by
  exact ⟨ho,_,hd,⟨⟨_,_,_,_,GridCost.log_bound p r hl,GridCost.bound hc hs,ht,
    FeeCost.sound r he hf,integer_total p h⟩⟩⟩

end Sharp.Windows.Strip
