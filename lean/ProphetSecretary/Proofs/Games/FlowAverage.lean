module

public import ProphetSecretary.Proofs.Games.FlowState
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Average over all pending sets. Splitting on one label pairs each
state with the state obtained by deleting that label. Differentiating
its two probabilities produces precisely the deletion term in the drift. -/

@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace Sharp.PS.Flow

variable {A S : State} {i : ℕ}

private theorem weight_absent (hi : i ∉ A) (hS : S ⊆ A) (s : ℝ) :
    weight (insert i A) S s = (1-s) * weight A S s := by
  have hc := Finset.card_le_card hS
  unfold weight
  rw [Finset.card_insert_of_notMem hi,
    show A.card + 1 - S.card = A.card - S.card + 1 by omega, pow_succ]
  ring

private theorem weight_present (hi : i ∉ A) (hS : S ⊆ A) (s : ℝ) :
    weight (insert i A) (insert i S) s = s * weight A S s := by
  unfold weight
  rw [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem (Finset.notMem_mono hS hi),
    Nat.add_sub_add_right, pow_succ]
  ring

private theorem average_insert (hi : i ∉ A) (f : State → ℝ → ℝ) :
    average (insert i A) f =
      fun s => (1-s)*average A f s + s*average A (fun S => f (insert i S)) s := by
  funext s
  unfold average
  rw [Finset.sum_powerset_insert hi, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun S hS => by
      rw [weight_absent hi (Finset.mem_powerset.mp hS), mul_assoc]
  · exact Finset.sum_congr rfl fun S hS => by
      rw [weight_present hi (Finset.mem_powerset.mp hS), mul_assoc]

private theorem average_empty (f : State → ℝ → ℝ) : average ∅ f = f ∅ := by
  funext s
  simp [average,weight]

theorem average_zero (A : State) (f : State → ℝ → ℝ) : average A f 0 = f ∅ 0 := by
  induction A using Finset.induction_on with
  | empty => rw [average_empty]
  | @insert i A hi ih => simp [average_insert hi,ih]

theorem average_one (A : State) (f : State → ℝ → ℝ) : average A f 1 = f A 1 := by
  induction A using Finset.induction_on generalizing f with
  | empty => rw [average_empty]
  | @insert i A hi ih => simp [average_insert hi,ih]

private theorem drift_insert (hi : i ∉ S) (f : State → ℝ) (s : ℝ) :
    drift f (insert i S) s =
      (f S - f (insert i S)) / s + drift (fun T => f (insert i T)) S s := by
  unfold drift
  rw [Finset.sum_insert hi, Finset.erase_insert hi]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.erase_insert_of_ne (show i ≠ j from fun he => hi (he ▸ hj))]

theorem average_deriv {A : State} {f : State → ℝ → ℝ} {d : State → ℝ} {s : ℝ}
    (hs : s ∈ Ioo 0 1) (hd : ∀ S ⊆ A, HasDerivWithinAt (f S) (d S) (Ici s) s) :
    HasDerivWithinAt (average A f)
      (∑ S ∈ A.powerset, weight A S s * (d S - drift (fun T => f T s) S s)) (Ici s) s := by
  induction A using Finset.induction_on generalizing f d with
  | empty =>
    rw [average_empty]
    simpa [weight,drift] using hd ∅ (Finset.Subset.refl _)
  | @insert i A hi ih =>
    have h0 := ih (f := f) (d := d) fun S hS =>
      hd S (hS.trans (Finset.subset_insert i A))
    have h1 := ih (f := fun S => f (insert i S)) (d := fun S => d (insert i S))
      fun S hS => hd _ (Finset.insert_subset_insert i hS)
    have hx := hasDerivWithinAt_id s (Ici s)
    rw [average_insert hi]
    refine (((hx.const_sub 1).fun_mul h0).fun_add (hx.fun_mul h1)).congr_deriv ?_
    rw [Finset.sum_powerset_insert hi]
    simp only [id_eq,average,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S hS
    have hSA := Finset.mem_powerset.mp hS
    rw [weight_absent hi hSA,weight_present hi hSA,drift_insert (Finset.notMem_mono hSA hi)]
    have hs0 := hs.1.ne'
    field_simp
    ring

end Sharp.PS.Flow
