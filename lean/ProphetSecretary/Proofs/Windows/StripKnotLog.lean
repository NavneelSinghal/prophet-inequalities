module

public import ProphetSecretary.Proofs.Windows.StripExactTrans
import Mathlib.Tactic.NormNum

/-! Checking the logarithms at the knots of the 4000- and 22-piece grids. -/

@[expose] public section
namespace Sharp.Windows.Strip
open IID.Middle Exact.SeriesBox

/-- Choose k so x / (3/5)^k lies in [3/5, 1]. Sixteen steps suffice
for x ≥ 1/4000. The checker verifies the reduced argument independently. -/
def knotExponent (x : ℚ) : ℕ :=
  ((List.range 16).find? fun k => decide ((3/5 : ℚ)^(k+1) ≤ x)).getD 16

def knotBox (x : ℚ) (k : ℕ) : Q :=
  (box (x / (3/5)^k)).ln.add ((Q.nat k).mul (box (3/5)).ln)

private theorem knotBox_holds {x : ℚ} {k : ℕ} (hx : x ≠ 0)
    (hr : (box (x / (3/5)^k)).logOK = true) :
    (knotBox x k).Holds (Real.log x) := by
  have hc := (box_holds (3/5)).ln (by decide +kernel)
  have he := ((box_holds (x / (3/5)^k)).ln hr).add ((Q.nat_holds k).mul hc)
  have hx' : (x:ℝ) ≠ 0 := by exact_mod_cast hx
  push_cast at he
  rw [Real.log_div hx' (by positivity), Real.log_pow, sub_add_cancel] at he
  exact he

def knotLogOK (n i : ℕ) (l : ℤ) : Bool :=
  if i = 0 ∨ i = n then decide (l = 0)
  else
    let x := (i:ℚ)/n
    let k := knotExponent x
    decide (x ≠ 0) && (box (x / (3/5)^k)).logOK &&
      inside (knotBox x k) (-((l:ℚ)+120)/10^9) (-(l:ℚ)/10^9)

theorem knotLog_sound {n i : ℕ} {l : ℤ} (h : knotLogOK n i l = true) :
    Real.log ((i:ℝ)/n) ∈ Set.Icc (-((l:ℝ)+120)/10^9) (-(l:ℝ)/10^9) := by
  unfold knotLogOK at h
  split at h
  · have hl := of_decide_eq_true h
    subst l
    rename_i hi
    rcases hi with rfl | rfl <;> norm_num [Set.mem_Icc, Real.log_div_self]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have he := inside_sound (knotBox_holds h.1.1 h.1.2) h.2
    push_cast at he
    exact he

example : knotLogOK 4000 1 8294049640 = true := by decide +kernel
example : knotLogOK 22 22 0 = true := by decide +kernel

end Sharp.Windows.Strip
