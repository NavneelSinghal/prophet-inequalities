module

public import ProphetSecretary.Proofs.Fixed.GainBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two contributions to the increase in B in fix.tex:652–655.
We sum explicitly over subsets with independent inclusion probabilities
to interpret the conditional mean difference in fix.tex:502–504. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Fixed.Gain
open Loss Reduction

def gen (F : Reduction) (S : Finset ℕ) (z : ℝ) :=
  ∏ i ∈ S, (1+F.E.odds i*z)
def duration (F : Reduction) (S : Finset ℕ) :=
  ∫ z in (0:ℝ)..1, gen F S z
def b (F : Reduction) (s : ℝ) (S : Finset ℕ) :=
  s*duration F S + ∑ i ∈ S, F.E.odds i * F.e i * duration F (S.erase i)

variable {F : Reduction} {i : ℕ} {S : Finset ℕ}

theorem duration_eq (h : F.base) (S : Finset ℕ) (s : ℝ) :
    (∫ z in (0:ℝ)..1, F.E.generating S s z) = duration F S := by
  apply intervalIntegral.integral_congr
  intro z _
  unfold Normal.generating
  rw [finite_label_prod S.finite_toSet (fun i => 1+F.E.odds i*z)]
  simp [Normal.γ, h.2.1, gen]

theorem b_eq (h : F.base) (S : Finset ℕ) (s : ℝ) : F.E.B S s = b F s S := by
  unfold Normal.B b
  rw [h.2.1, integral_zero_measure, add_zero, one_mul, duration_eq h S s,
    finite_sum S.finite_toSet (fun i => F.E.odds i*(F.E.mean i-F.E.d)*
      (∫ z in (0:ℝ)..1, F.E.generating (↑S \ {i}) s z))]
  simp only [Finset.finite_toSet_toFinset, ← Finset.coe_erase, duration_eq h, Reduction.e,
    Reduction.d]

theorem gen_int (F : Reduction) (S : Finset ℕ) :
    IntervalIntegrable (gen F S) volume 0 1 := by
  apply Continuous.intervalIntegrable
  unfold gen
  fun_prop

theorem gen_ge_one (h : F.base) (hS : ↑S ⊆ F.labels) {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ gen F S z :=
  Finset.one_le_prod₀ fun _ hi =>
    le_add_of_nonneg_right (mul_nonneg (odds_pos h (hS hi)).le hz)

theorem duration_ge_one (h : F.base) (hS : ↑S ⊆ F.labels) :
    1 ≤ duration F S := by
  have hh := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_const (c := (1:ℝ))) (gen_int F S)
    (fun z hz => gen_ge_one h hS hz.1)
  simpa [duration] using hh

theorem duration_add (h : F.base) (hS : ↑S ⊆ F.labels) (hi : i ∈ F.labels) (hiS : i ∉ S) :
    F.E.odds i/2 ≤ duration F (insert i S) - duration F S := by
  have hK := odds_pos h hi
  unfold duration
  rw [← intervalIntegral.integral_sub (gen_int F _) (gen_int F _)]
  calc
    _ = ∫ z in (0:ℝ)..1, F.E.odds i*z := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on zero_le_one
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)
        ((gen_int F _).sub (gen_int F _))
      intro z hz
      have hh := mul_le_mul_of_nonneg_left (gen_ge_one h hS hz.1) (mul_nonneg hK.le hz.1)
      unfold gen at *
      rw [Finset.prod_insert hiS]
      simp only [Pi.mul_apply, id_eq]
      linarith only [hh]

theorem b_add (h : F.base) (hS : ↑S ⊆ F.labels) (hi : i ∈ F.labels) (hiS : i ∉ S)
    (he : ∀ i ∈ F.labels, 0 ≤ F.e i) {s : ℝ} (hs : 0 ≤ s) :
    F.E.odds i*(F.e i+s/2) ≤ b F s (insert i S)-b F s S := by
  have h₁ := mul_le_mul_of_nonneg_left (duration_add h hS hi hiS) hs
  have h₂ := mul_le_mul_of_nonneg_left (duration_ge_one h hS)
    (mul_nonneg (odds_pos h hi).le (he i hi))
  have h₃ : (∑ j ∈ S, F.E.odds j * F.e j * duration F (S.erase j)) ≤
      ∑ j ∈ S, F.E.odds j * F.e j * duration F ((insert i S).erase j) := by
    apply Finset.sum_le_sum
    intro j hj
    have hij : i ≠ j := by rintro rfl; exact hiS hj
    rw [Finset.erase_insert_of_ne hij]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (odds_pos h (hS hj)).le (he j (hS hj)))
    have h' : ↑(S.erase j) ⊆ F.labels := fun _ hmem => hS (Finset.mem_of_mem_erase hmem)
    linarith only [odds_pos h hi, duration_add h h' hi
      (fun hi' => hiS (Finset.mem_of_mem_erase hi'))]
  unfold b
  rw [Finset.sum_insert hiS, Finset.erase_insert hiS]
  linarith only [h₁, h₂, h₃]

def weight (p : ℕ → ℝ) (S A : Finset ℕ) :=
  (∏ j ∈ A, p j) * ∏ j ∈ S \ A, (1-p j)

theorem total_weight (p : ℕ → ℝ) (S : Finset ℕ) :
    ∑ A ∈ S.powerset, weight p S A = 1 := by
  unfold weight
  rw [← Finset.prod_add p (fun j => 1-p j)]
  simp

theorem weight_nonneg {p : ℕ → ℝ} (hp : ∀ j ∈ S, p j ∈ Icc (0:ℝ) 1)
    {A : Finset ℕ} (hA : A ⊆ S) : 0 ≤ weight p S A :=
  mul_nonneg (Finset.prod_nonneg (fun j hj => (hp j (hA hj)).1))
    (Finset.prod_nonneg (fun j hj => sub_nonneg.mpr (hp j (Finset.mem_sdiff.mp hj).1).2))

def marginal (p : ℕ → ℝ) (S : Finset ℕ) (i : ℕ) (f : Finset ℕ → ℝ) :=
  ∑ A ∈ S.powerset, weight p S A * (f (insert i A) - f A)

theorem marginal_eq (h : F.base) (i : ℕ) :
    F.Δ i = marginal F.z ((finite h).toFinset.erase i) i (b F F.a) := by
  let S := (finite h).toFinset.erase i
  have hcoe : (S : Set ℕ) = F.labels \ {i} := by simp [S]
  unfold Reduction.Δ marginal
  dsimp only
  rw [← hcoe, tsum_eq_sum (s := S.powerset) (by
    intro A hA
    rw [ite_eq_right (by simpa using hA : ¬ (A : Set ℕ) ⊆ S)])]
  apply Finset.sum_congr rfl
  intro A hA
  rw [ite_eq_left (Finset.coe_subset.mpr (Finset.mem_powerset.mp hA)),
    ← Finset.coe_sdiff, finite_label_prod (S \ A).finite_toSet (fun j => 1-F.z j),
    ← Finset.coe_insert,
    b_eq h, b_eq h]
  simp only [weight, Finset.finite_toSet_toFinset, S]

theorem delta_lower (h : F.base) (hr : Regular F) (he : ∀ i ∈ F.labels, 0 ≤ F.e i)
    (hi : i ∈ F.labels) :
    F.E.odds i*(F.e i+F.a/2) ≤ F.Δ i := by
  let S := (finite h).toFinset.erase i
  have hS : ↑S ⊆ F.labels := fun j hj =>
    (finite h).mem_toFinset.mp (Finset.mem_of_mem_erase hj)
  have hz : ∀ j ∈ S, F.z j ∈ Icc (0:ℝ) 1 := fun j hj =>
    Ioo_subset_Icc_self (z_mem h hr (hS hj))
  rw [marginal_eq h]
  calc
    _ = (∑ A ∈ S.powerset, weight F.z S A) * (F.E.odds i*(F.e i+F.a/2)) := by
      rw [total_weight, one_mul]
    _ ≤ _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro A hA
      have hA' := Finset.mem_powerset.mp hA
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg hz hA')
      exact b_add h (fun j hj => hS (hA' hj)) hi
        (fun hi' => Finset.notMem_erase i _ (hA' hi')) he (a_mem h).1.le

end Sharp.Fixed.Gain
