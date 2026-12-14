module

public import ProphetSecretary.Proofs.Fixed.GainVariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The finite product coupling of fix.tex:512–521. The two probabilities
for each coordinate specify its conditional law when the indicator
at the cutoff is absent or present. Averaging over that indicator
recovers its marginal, even for an arbitrary test function. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Fixed.Gain

variable {S : Finset ℕ} {p q : ℕ → ℝ} {f g : Finset ℕ → ℝ} {i : ℕ}

theorem expect_congr (hp : ∀ i ∈ S, p i = q i) (f : Finset ℕ → ℝ) :
    expect p S f = expect q S f := by
  apply Finset.sum_congr rfl
  intro A hA
  unfold weight
  rw [Finset.prod_congr rfl (fun i hi => hp i (Finset.mem_powerset.mp hA hi)),
    Finset.prod_congr rfl (fun i hi => congrArg (fun x => 1-x)
      (hp i (Finset.mem_sdiff.mp hi).1))]

theorem expect_mono (hp : ∀ i ∈ S, p i ∈ Icc 0 1) (hf : ∀ A ⊆ S, f A ≤ g A) :
    expect p S f ≤ expect p S g :=
  Finset.sum_le_sum fun _ hA => mul_le_mul_of_nonneg_left (hf _ (Finset.mem_powerset.mp hA))
    (weight_nonneg hp (Finset.mem_powerset.mp hA))

@[simp] theorem expect_const (p : ℕ → ℝ) (S : Finset ℕ) (c : ℝ) :
    expect p S (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, total_weight, one_mul]

theorem expect_add (p : ℕ → ℝ) (S : Finset ℕ) (f g : Finset ℕ → ℝ) :
    expect p S (fun A => f A + g A) = expect p S f + expect p S g := by
  simp only [expect, mul_add, Finset.sum_add_distrib]

theorem expect_sub (p : ℕ → ℝ) (S : Finset ℕ) (f g : Finset ℕ → ℝ) :
    expect p S (fun A => f A - g A) = expect p S f - expect p S g := by
  simp only [expect, mul_sub, Finset.sum_sub_distrib]

theorem expect_mul (p : ℕ → ℝ) (S : Finset ℕ) (c : ℝ) (f : Finset ℕ → ℝ) :
    expect p S (fun A => c * f A) = c * expect p S f := by
  unfold expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem expect_sum (p : ℕ → ℝ) (S J : Finset ℕ) (f : ℕ → Finset ℕ → ℝ) :
    expect p S (fun A => ∑ j ∈ J, f j A) = ∑ j ∈ J, expect p S (f j) := by
  unfold expect
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem expect_mem (p : ℕ → ℝ) (hi : i ∈ S) :
    expect p S (fun B => ind (i ∈ B)) = p i := by
  have hh := covariance p (fun _ => 1) hi
  simp only [mul_one, marginal, sub_self, mul_zero, Finset.sum_const_zero] at hh
  have he : center p i = fun B => ind (i ∈ B) - p i := by
    funext B
    by_cases h : i ∈ B <;> simp [center,ind,h]
  rw [he, expect_sub, expect_const] at hh
  exact sub_eq_zero.mp hh

def condProb (r₀ r₁ : ℕ → ℝ) (A : Finset ℕ) (i : ℕ) := if i ∈ A then r₁ i else r₀ i

theorem coupling (r₀ r₁ : ℕ → ℝ) (hm : ∀ i ∈ S, (1-p i)*r₀ i + p i*r₁ i = q i)
    (f : Finset ℕ → ℝ) :
    expect p S (fun A => expect (condProb r₀ r₁ A) S f) = expect q S f := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [expect, weight]
  | @insert i S hi ih =>
    have hh := ih (fun j hj => hm j (Finset.mem_insert_of_mem hj))
    let g := fun A => f (insert i A)
    have h₀ : expect p S (fun A => expect (condProb r₀ r₁ A) (insert i S) f) =
        (1-r₀ i) * expect q S f + r₀ i * expect q S g := by
      rw [← hh f, ← hh g, ← expect_mul, ← expect_mul, ← expect_add]
      apply Finset.sum_congr rfl
      intro A hA
      have ha : i ∉ A := fun hi' => hi (Finset.mem_powerset.mp hA hi')
      dsimp only
      rw [split_expect _ _ hi, show condProb r₀ r₁ A i = r₀ i by simp [condProb, ha]]
    have h₁ : expect p S (fun A => expect (condProb r₀ r₁ (insert i A)) (insert i S) f) =
        (1-r₁ i) * expect q S f + r₁ i * expect q S g := by
      rw [← hh f, ← hh g, ← expect_mul, ← expect_mul, ← expect_add]
      apply Finset.sum_congr rfl
      intro A _
      dsimp only
      have ha : ∀ j ∈ S, condProb r₀ r₁ (insert i A) j = condProb r₀ r₁ A j := by
        intro j hj
        have hji : j ≠ i := by rintro rfl; exact hi hj
        simp [condProb, hji]
      rw [split_expect _ _ hi, show condProb r₀ r₁ (insert i A) i = r₁ i by simp [condProb],
        expect_congr ha f, expect_congr ha g]
    rw [split_expect p _ hi, h₀, h₁, split_expect q f hi, ← hm i (Finset.mem_insert_self _ _)]
    unfold g
    ring

end Sharp.Fixed.Gain
