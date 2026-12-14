module

public import ProphetSecretary.Proofs.Windows.StripPrefixGrid
import Mathlib.Tactic.Linarith

/-! Sum a column of rational lower or upper estimates by bounding each
entry by an integer multiple of one billionth. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.Strip.GridCost
open StripChord

variable {u : ℕ → ℚ} {w : ℕ → ℤ} {n : ℕ}

def upperItem (u : ℕ → ℚ) (w : ℕ → ℤ) (i : ℕ) := decide (u i ≤ q w i)
def lowerItem (u : ℕ → ℚ) (w : ℕ → ℤ) (i : ℕ) := decide (q w i ≤ u i)
def avg (w : ℕ → ℤ) (n : ℕ) := (subtotal w n:ℚ)/(4000*S)

theorem avg_cast (w : ℕ → ℤ) (n : ℕ) :
    (avg w n:ℝ) = (∑ i ∈ Finset.range n, scaled w i)/4000 := by
  rw [avg,subtotal_eq]
  unfold scaled
  push_cast
  rw [← Finset.sum_div]
  ring

theorem upper_total (h : Span (upperItem u w) 0 n) :
    (∑ i ∈ Finset.range n, (u i:ℝ))/4000 ≤ (avg w n:ℝ) := by
  rw [avg_cast]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) (by norm_num)
  intro i hi
  rw [← q_cast]
  exact Rat.cast_le.mpr (of_decide_eq_true (h i (Nat.zero_le _) (Finset.mem_range.mp hi)))

theorem lower_total (h : Span (lowerItem u w) 0 n) :
    (avg w n:ℝ) ≤ (∑ i ∈ Finset.range n, (u i:ℝ))/4000 := by
  rw [avg_cast]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) (by norm_num)
  intro i hi
  rw [← q_cast]
  exact Rat.cast_le.mpr (of_decide_eq_true (h i (Nat.zero_le _) (Finset.mem_range.mp hi)))

def z (L : ℕ → ℤ) (j i : ℕ) : ℚ := 1 - ((pairSum L j-pairSum L i:ℤ):ℚ)/(8000*S)
def mid (L : ℕ → ℤ) (j i : ℕ) : ℚ :=
  1 - ((4*(pairSum L j-pairSum L i)-3*L i-L (i+1):ℤ):ℚ)/(32000*S)
def height (W : ℕ → ℤ) (j : ℕ) : ℚ := (subtotal W j:ℚ)/(4000*S)
def middleH (W : ℕ → ℤ) (i : ℕ) : ℚ := ((2*subtotal W i+W i:ℤ):ℚ)/(8000*S)

variable {i j : ℕ}

theorem z_L (p : Input) (r : Row) (hij : i ≤ j) (hj : j ≤ 4000) :
    ζ (p.full r).p.L 1 ((p.full r).t j) ((p.full r).t i) = (z p.d.L j i:ℝ) := by
  rw [p.zeta_L r 1 hij hj,z]
  push_cast; ring

theorem z_U (p : Input) (r : Row) (hij : i ≤ j) (hj : j ≤ 4000) :
    ζ (p.full r).p.U 1 ((p.full r).t j) ((p.full r).t i) = (z p.d.U j i:ℝ) := by
  rw [p.zeta_U r 1 hij hj,z]
  push_cast; ring

theorem mid_L (p : Input) (r : Row) (ha : (p.full r).valid) (hij : i < j) (hj : j ≤ 4000) :
    ζ (p.full r).p.L 1 ((p.full r).t j) (StripDP.Prefix.mid (p.full r) i) =
      (mid p.d.L j i:ℝ) := by
  rw [p.zeta_mid r ha hij hj,mid]
  push_cast; rfl

theorem H (p : Input) (r : Row) (hj : j ≤ 4000) :
    (p.full r).p.H ((p.full r).t j) = (height p.weight j:ℝ) := by
  rw [p.H_node r hj,height]
  push_cast; rfl

theorem H_mid (p : Input) (r : Row) (hi : i < 4000) :
    (p.full r).p.H (StripDP.Prefix.mid (p.full r) i) = (middleH p.weight i:ℝ) := by
  rw [p.H_mid r hi,middleH]
  push_cast; rfl

end Sharp.Windows.Strip.GridCost
