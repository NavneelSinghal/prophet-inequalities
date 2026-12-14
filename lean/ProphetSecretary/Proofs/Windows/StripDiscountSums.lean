module

public import ProphetSecretary.Proofs.Windows.StripSum
import Mathlib.Tactic.Ring

/-! Integer prefix sums of both moments for the discount calculation. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.Strip.GridCost
open StripChord

def momB (w old : ℕ → ℤ) := subtotal (fun k => w k * (2*subtotal old k + old k))

def momLeft (w : ℕ → ℤ) (i j : ℕ) : ℚ :=
  ((subtotal w j - subtotal w i : ℤ) : ℚ)/(4000*S)

def momRight (w old : ℕ → ℤ) (i j : ℕ) : ℚ :=
  ((momB w old j - momB w old i : ℤ) : ℚ)/(2*(4000*S)^2)

theorem height_cast (p : Input) (r : Row) (old : ℕ → ℤ) (i : ℕ) :
    DiscountGrid.height (p.full r) (scaled old) i = (GridCost.height old i : ℝ) := by
  rw [DiscountGrid.height,show (p.full r).m = 4000 from rfl,Nat.cast_ofNat]
  exact (avg_cast old i).symm

theorem totals_cast (p : Input) (r : Row) (w old : ℕ → ℤ) {i j : ℕ} (hij : i ≤ j) :
    DiscountGrid.totals (p.full r) (scaled w) (scaled old) i j =
      ⟨(momLeft w i j : ℝ),(momRight w old i j : ℝ)⟩ := by
  rw [DiscountGrid.totals,show (p.full r).m = 4000 from rfl,Nat.cast_ofNat]
  congr 1
  · rw [momLeft,subtotal_eq,subtotal_eq,← Finset.sum_Ico_eq_sub _ hij]
    unfold scaled
    push_cast
    rw [← Finset.sum_div]
    ring
  · rw [momRight,momB,subtotal_eq,subtotal_eq,← Finset.sum_Ico_eq_sub _ hij]
    push_cast
    rw [Finset.sum_div,Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [height_cast,height_cast,height,height,subtotal]
    unfold scaled
    push_cast
    ring

end Sharp.Windows.Strip.GridCost
