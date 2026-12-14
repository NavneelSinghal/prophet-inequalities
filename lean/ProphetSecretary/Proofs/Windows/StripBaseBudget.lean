module

public import ProphetSecretary.Proofs.Windows.StripChargeBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A rational test for the cell trapezoids in the base cost. The rounded
integer upper bounds can be added without accumulating denominators. -/
@[expose] public section
noncomputable section
open Real Set
namespace Sharp.Windows.Strip.GridCost
open StripChord WeightsMesh StripDP

variable {p : Input} {r : Row} {L y : ℕ → ℤ} {b : ℤ}

def q (w : ℕ → ℤ) (i : ℕ) : ℚ := (w i:ℚ)/S

def logTerm (L : ℕ → ℤ) (i : ℕ) : ℚ := i/4000*(-q L i)

def cap (p : Input) (r : Row) (L : ℕ → ℤ) (i : ℕ) : ℚ :=
  1-i/4000+logTerm L i+1/q p.d.U i-1/((gInt r.base:ℚ)/S)

def cell (p : Input) (r : Row) (L : ℕ → ℤ) (i : ℕ) : ℚ :=
  q p.d.U i+q p.d.U (i+1)+q p.weight i*(cap p r L i+cap p r L (i+1))-
  q p.ratio i*(q p.d.U i+q p.d.U (i+1)-q p.d.L i-q p.d.L (i+1))

def cellOK (p : Input) (r : Row) (L y : ℕ → ℤ) (i : ℕ) :=
  decide (cell p r L i ≤ q y i)

def subtotal (y : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => subtotal y i + y i

theorem subtotal_eq (i : ℕ) : subtotal y i = ∑ j ∈ Finset.range i, y j := by
  induction i with
  | zero => simp [subtotal]
  | succ i ih => rw [subtotal,ih,Finset.sum_range_succ]

def Logs (L : ℕ → ℤ) := ∀ i : ℕ, i ≤ 4000 → log ((i:ℝ)/4000) ≤ -(L i:ℝ)/10^9

theorem q_cast (w : ℕ → ℤ) (i : ℕ) : (q w i:ℝ) = scaled w i := by
  simp [scaled,q]

theorem log_bound (p : Input) (r : Row) (hl : Logs L) (i : ℕ) (hi : i ≤ 4000) :
    (p.full r).t i * log ((p.full r).t i) ≤ (logTerm L i:ℝ) := by
  have ht : (p.full r).t i = (i:ℝ)/4000 := by norm_num [Input.full,Kernel.tables,Input.test,Test.t]
  rw [ht,logTerm]
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh := hl i hi
  norm_num [q_cast,scaled,S,neg_div] at hh ⊢
  exact hh

theorem cap_cast (p : Input) (r : Row) (L : ℕ → ℤ) (i : ℕ) :
    (cap p r L i:ℝ) = BaseCost.endpoint (p.full r) (fun k => (logTerm L k:ℝ)) i := by
  change _ = BaseCost.endpoint (p.test r) (fun k => (logTerm L k:ℝ)) i
  rw [BaseCost.endpoint,p.right,cap]
  have hg : (p.test r).g = (gInt r.base:ℝ)/S := reward_eq r.base
  have ht : (p.test r).t i = (i:ℝ)/4000 := by norm_num [Input.test,Test.t]
  rw [hg,ht]
  push_cast
  rw [q_cast]

theorem cell_cast (p : Input) (r : Row) (L : ℕ → ℤ) (i : ℕ) :
    (cell p r L i:ℝ) = BaseCost.value (p.full r) (scaled p.weight) (scaled p.ratio)
      (BaseCost.endpoint (p.full r) (fun k => (logTerm L k:ℝ))) i := by
  rw [cell]
  push_cast
  simp only [q_cast,cap_cast,BaseCost.value]
  change _ = (p.test r).p.U ((p.test r).t i) + (p.test r).p.U ((p.test r).t (i+1)) +
    _ - _ * ((p.test r).p.U ((p.test r).t i) + (p.test r).p.U ((p.test r).t (i+1))
      - (p.test r).p.L ((p.test r).t i) - (p.test r).p.L ((p.test r).t (i+1)))
  rw [p.right,p.right,p.left,p.left]

theorem bound (hc : Span (cellOK p r L y) 0 4000) (hs : subtotal y 4000 ≤ b*8000) :
    (∑ i ∈ Finset.range 4000, BaseCost.value (p.full r) (scaled p.weight) (scaled p.ratio)
      (BaseCost.endpoint (p.full r) (fun k => (logTerm L k:ℝ))) i)/8000 ≤ (b:ℝ)/S := by
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 8000)).mpr
  have he : (∑ i ∈ Finset.range 4000, scaled y i) ≤ (b:ℝ)/S * 8000 := by
    rw [subtotal_eq] at hs
    have hu : (∑ i ∈ Finset.range 4000, (y i:ℝ)) ≤ b * (8000:ℝ) := by exact_mod_cast hs
    unfold scaled
    rw [← Finset.sum_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hu S_pos.le
  refine le_trans (Finset.sum_le_sum ?_) he
  intro i hi
  rw [← cell_cast,← q_cast]
  exact Rat.cast_le.mpr (of_decide_eq_true (hc i (Nat.zero_le _) (Finset.mem_range.mp hi)))

end Sharp.Windows.Strip.GridCost
