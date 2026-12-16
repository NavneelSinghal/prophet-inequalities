module

public import ProphetSecretary.Proofs.IID.Prizes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
open MeasureTheory Set Real Sharp.IID.Finite
open scoped Classical ENNReal BigOperators

namespace Sharp.PS.Witness

/- Appendix A (finite.tex). Measure all prizes in units of 10⁻¹⁸.
The common change of units cancels in the ratio. Index j starts at zero,
so its midpoint is (2j+1)/2000. -/
def m : ℕ := 1000
def n : ℕ := 100000000
def S : ℕ := 1000000000000000000
def D : ℕ := 100000000000000
def d : ℕ := 822000000000000000
def H : ℕ := 10000000000000000000000000000

def y (j : ℕ) : ℕ :=
  1223696206175000000 + 192424700000000 * j + 24700000000 * j * j

def level : ℕ → ℕ
  | 0 => d
  | j+1 => y j

theorem midpoint (j : ℕ) :
    (y j : ℝ) = S * (1.2236 + 0.1924 * ((2*(j:ℝ)+1)/2000) +
      0.0247 * ((2*(j:ℝ)+1)/2000)^2) := by
  unfold y S
  push_cast
  ring

theorem y_mono : StrictMono y := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  unfold y
  have : i*i ≤ (i+1)*(i+1) := Nat.mul_le_mul (by omega) (by omega)
  simp only [mul_assoc]
  omega

theorem level_mono : StrictMono level := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  cases i with
  | zero => decide
  | succ i => exact y_mono (Nat.lt_succ_self i)

theorem y_pos (j : ℕ) : 0 < (y j : ℝ) := by
  exact_mod_cast lt_of_lt_of_le (by decide : 0 < y 0) (y_mono.monotone (Nat.zero_le j))

theorem y_lt {j : ℕ} (hj : j < m) : (y j : ℝ) < H := by
  exact_mod_cast (y_mono hj).trans (by decide : y m < H)

noncomputable section

def a : ℝ := 407 / D
def p : ℝ := 1 / S
def z : ℝ := 1 - m*a - p

def μ : Law := ENNReal.ofReal z • Measure.dirac 0 +
  ENNReal.ofReal p • Measure.dirac (H : ℝ) +
  ∑ j ∈ Finset.range m, ENNReal.ofReal a • Measure.dirac (y j : ℝ)

theorem ha : 0 ≤ a := by norm_num [a,D]
theorem hp : 0 ≤ p := by norm_num [p,S]
theorem hz : 0 ≤ z := by norm_num [z,m,p,S,a,D]
theorem hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg _

theorem sums (f : ℝ → ℝ) :
    Integrable f (∑ j ∈ Finset.range m, ENNReal.ofReal a • Measure.dirac (y j : ℝ)) :=
  integrable_finsetSum_measure.mpr fun _ _ => atom_int _ _ _

theorem expectation (f : ℝ → ℝ) :
    (∫ x, f x ∂μ) = z*f 0 + p*f H + ∑ j ∈ Finset.range m, a*f (y j) := by
  unfold μ
  rw [integral_add_measure ((atom_int _ _ f).add_measure (atom_int _ _ f)) (sums f),
    integral_add_measure (atom_int _ _ f) (atom_int _ _ f),
    integral_finsetSum_measure (fun _ _ => atom_int _ _ _)]
  simp only [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal hz, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hp, smul_eq_mul]

theorem offer : Offer μ := by
  refine ⟨⟨?_⟩, ?_, ((atom_int _ _ id).add_measure (atom_int _ _ id)).add_measure (sums id)⟩
  · simp only [μ, add_apply, sum_apply, smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => ha), ← ENNReal.ofReal_add hz hp,
      ← ENNReal.ofReal_add (add_nonneg hz hp) (Finset.sum_nonneg fun _ _ => ha),
      Finset.sum_const, nsmul_eq_mul, Finset.card_range]
    rw [show z + p + m * a = 1 by unfold z; ring, ENNReal.ofReal_one]
  · rw [ae_iff]
    simp [μ]

theorem mass {s : Set ℝ} (hs : MeasurableSet s) :
    μ.real s = z*s.indicator (fun _ => (1:ℝ)) 0 + p*s.indicator (fun _ => (1:ℝ)) H +
      ∑ j ∈ Finset.range m, a*s.indicator (fun _ => (1:ℝ)) (y j) := by
  simpa [integral_indicator_const _ hs] using expectation (s.indicator (fun _ => (1:ℝ)))

/-- The probability of a draw strictly below y j. Dropping the jackpot
from the tail only weakens the lower bound. -/
theorem failure {j : ℕ} (hj : j < m) :
    μ.real (Iio (y j : ℝ)) ≤ 1 - ((m:ℝ)-j)*a := by
  rw [mass measurableSet_Iio, indicator_of_mem (show (0:ℝ) ∈ Iio (y j : ℝ) from y_pos _),
    indicator_of_notMem (show (H:ℝ) ∉ Iio (y j : ℝ) from (y_lt hj).not_gt)]
  rw [← Finset.sum_range_add_sum_Ico _ hj.le,
    Finset.sum_congr (rfl : Finset.range j = _) (g:=fun _ => a) (by
      intro i hi
      rw [indicator_of_mem (show (y i:ℝ) ∈ Iio (y j:ℝ) from
        Nat.cast_lt.mpr (y_mono (Finset.mem_range.mp hi))), mul_one]),
    Finset.sum_eq_zero (s:=Finset.Ico j m) (by
      intro i hi
      rw [indicator_of_notMem (show (y i:ℝ) ∉ Iio (y j:ℝ) from
        (Nat.cast_le.mpr (y_mono.monotone (Finset.mem_Ico.mp hi).1)).not_gt), mul_zero]),
    Finset.sum_const, nsmul_eq_mul, Finset.card_range]
  unfold z
  linarith [hp]

theorem jackpot_failure : μ.real (Iio (H:ℝ)) = 1-p := by
  rw [mass measurableSet_Iio,
    indicator_of_mem (show (0:ℝ) ∈ Iio (H:ℝ) from by norm_num [H]),
    indicator_of_notMem (show (H:ℝ) ∉ Iio (H:ℝ) from lt_irrefl _),
    Finset.sum_congr (rfl : Finset.range m = _) (g:=fun _ => a) (by
      intro i hi
      rw [indicator_of_mem (show (y i:ℝ) ∈ Iio (H:ℝ) from y_lt (Finset.mem_range.mp hi)), mul_one]),
    Finset.sum_const, nsmul_eq_mul, Finset.card_range]
  unfold z
  ring

end
end Sharp.PS.Witness
