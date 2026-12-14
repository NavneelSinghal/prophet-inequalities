module

public import ProphetSecretary.Proofs.Games.FlowAverage
import all ProphetSecretary.Proofs.Games.FlowAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Independent thinning, ran.tex:883–894, and the negative covariance
of an increasing and a decreasing function of the pending set,
ran.tex:928–938. At each step we condition on one Bernoulli indicator.
The covariance estimate follows by multiplying the two differences
of conditional means, which have opposite signs. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Prices.Conditional
open PS.Flow

def avg (S : State) (u : ℝ) (f : State → ℝ) :=
  ∑ A ∈ S.powerset, weight S A u * f A

variable {S : State} {i : ℕ} {u : ℝ} {f g : State → ℝ}

theorem avg_insert (hi : i ∉ S) (u : ℝ) (f : State → ℝ) :
    avg (insert i S) u f = (1-u)*avg S u f + u*avg S u (fun A => f (insert i A)) :=
  congrFun (average_insert hi (fun A _ => f A)) u

@[simp] theorem avg_empty (u : ℝ) (f : State → ℝ) : avg ∅ u f = f ∅ := by
  simp [avg,weight]

theorem weight_ge (hu : u ∈ Icc 0 1) (S A : State) : 0 ≤ weight S A u :=
  mul_nonneg (pow_nonneg hu.1 _) (pow_nonneg (sub_nonneg.mpr hu.2) _)

theorem avg_mono (hu : u ∈ Icc 0 1) (hf : ∀ A ⊆ S, f A ≤ g A) :
    avg S u f ≤ avg S u g :=
  Finset.sum_le_sum fun A hA =>
    mul_le_mul_of_nonneg_left (hf A (Finset.mem_powerset.mp hA)) (weight_ge hu S A)

@[simp] theorem avg_const (S : State) (u c : ℝ) : avg S u (fun _ => c) = c := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [avg_insert hi,ih]; ring

theorem avg_add (S : State) (u : ℝ) (f g : State → ℝ) :
    avg S u (fun A => f A + g A) = avg S u f + avg S u g := by
  simp only [avg,mul_add,Finset.sum_add_distrib]

theorem avg_sub (S : State) (u : ℝ) (f g : State → ℝ) :
    avg S u (fun A => f A - g A) = avg S u f - avg S u g := by
  simp only [avg,mul_sub,Finset.sum_sub_distrib]

theorem avg_mul (S : State) (u c : ℝ) (f : State → ℝ) :
    avg S u (fun A => c*f A) = c*avg S u f := by
  unfold avg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem thin (S : State) (u w : ℝ) (f : State → ℝ) :
    avg S u (fun A => avg A w f) = avg S (w*u) f := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i S hi ih =>
    have hh : avg S u (fun A => avg (insert i A) w f) =
        (1-w)*avg S (w*u) f + w*avg S (w*u) (fun A => f (insert i A)) := by
      rw [← ih, ← ih, ← avg_mul, ← avg_mul, ← avg_add]
      apply Finset.sum_congr rfl
      intro A hA
      exact congrArg (weight S A u * ·)
        (avg_insert (Finset.notMem_mono (Finset.mem_powerset.mp hA) hi) w f)
    rw [avg_insert hi,avg_insert hi (w*u),ih,hh]
    ring

theorem opposite (hu : u ∈ Icc 0 1)
    (hf : ∀ A ⊆ S, ∀ B ⊆ A, f A ≤ f B) (hg : ∀ A ⊆ S, ∀ B ⊆ A, g B ≤ g A) :
    avg S u (fun A => f A * g A) ≤ avg S u f * avg S u g := by
  induction S using Finset.induction_on generalizing f g with
  | empty => simp
  | @insert i S hi ih =>
    let f' (A : State) := f (insert i A)
    let g' (A : State) := g (insert i A)
    have h₀ := ih (f := f) (g := g)
      (fun A hA => hf A (hA.trans (Finset.subset_insert i S)))
      (fun A hA => hg A (hA.trans (Finset.subset_insert i S)))
    have h₁ := ih (f := f') (g := g')
      (fun _ hA _ hB => hf _ (Finset.insert_subset_insert i hA) _ (Finset.insert_subset_insert i hB))
      (fun _ hA _ hB => hg _ (Finset.insert_subset_insert i hA) _ (Finset.insert_subset_insert i hB))
    have h₂ : avg S u f' ≤ avg S u f := avg_mono hu fun A hA =>
      hf _ (Finset.insert_subset_insert i hA) _ (Finset.subset_insert i A)
    have h₃ : avg S u g ≤ avg S u g' := avg_mono hu fun A hA =>
      hg _ (Finset.insert_subset_insert i hA) _ (Finset.subset_insert i A)
    have hh := mul_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2))
      (mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₃))
    rw [avg_insert hi,avg_insert hi u f,avg_insert hi u g]
    exact (add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hu.2))
      (mul_le_mul_of_nonneg_left h₁ hu.1)).trans (by unfold f' g' at *; linarith only [hh])

theorem avg_anti (hf : ∀ A ⊆ S, ∀ B ⊆ A, f A ≤ f B) {v : ℝ}
    (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1) (hle : u ≤ v) : avg S v f ≤ avg S u f := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i S hi ih =>
    let f' (A : State) := f (insert i A)
    have h₀ := ih (f := f) (fun A hA => hf A (hA.trans (Finset.subset_insert i S)))
    have h₁ := ih (f := f') (fun _ hA _ hB =>
      hf _ (Finset.insert_subset_insert i hA) _ (Finset.insert_subset_insert i hB))
    have h₂ : avg S u f' ≤ avg S u f := avg_mono hu fun A hA =>
      hf _ (Finset.insert_subset_insert i hA) _ (Finset.subset_insert i A)
    rw [avg_insert hi,avg_insert hi u]
    exact (add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hv.2))
      (mul_le_mul_of_nonneg_left h₁ hv.1)).trans (by
        unfold f' at *
        linarith only [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr h₂)])

end Sharp.Prices.Conditional
