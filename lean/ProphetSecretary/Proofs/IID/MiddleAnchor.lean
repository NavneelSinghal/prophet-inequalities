module

public import ProphetSecretary.Proofs.IID.MiddleCert
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Sharp.IID.Middle.Cover
variable {x : ℝ} {a : ℤ} {q : Q}

theorem anchorLow (h : q.Holds x) (hc : 196793*10000 ≤ q.lo) :
    196793 ≤ 10^36 * x := by
  have he := (Q.val_le.mpr hc).trans h.1
  norm_num [Q.val,Q.scale] at he
  linarith only [he]

theorem anchorHigh (h : q.Holds x) (hc : q.hi ≤ a*10000) :
    10^36 * x ≤ (a:ℝ) := by
  have he := h.2.trans (Q.val_le.mpr hc)
  norm_num [Q.val,Q.scale] at he
  linarith only [he]

end Sharp.IID.Middle.Cover
