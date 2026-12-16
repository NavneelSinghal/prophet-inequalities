module

public import ProphetSecretary.Proofs.Games.FlowState

/-! The additional rate in ps/limits.tex, averaged over the set of pending
labels. Only indices below N count as slots. A background label alters the
weights on subsets but leaves the distribution of the slot count unchanged. -/

@[expose] public section
noncomputable section
open Real Set
open scoped Classical
namespace Sharp.PS.Flow

namespace Charge

variable {A : State} {N i : ℕ} {s : ℝ}

private def moment (N : ℕ) (A : State) (s : ℝ) (f : ℝ → ℝ) :=
  ∑ S ∈ A.powerset, weight A S s * f (pending N S)

private lemma pending_insert (N : ℕ) (hi : i ∉ A) :
    (pending N (insert i A) : ℝ) = pending N A + if i < N then 1 else 0 := by
  have hn : i ∉ A.filter (fun j => j < N) := fun h => hi (Finset.mem_filter.mp h).1
  unfold pending
  rw [Finset.filter_insert]
  split <;> simp [Finset.card_insert_of_notMem hn]

/-- Split subsets according as the new label has arrived or is pending. -/
private lemma insert_moment (N : ℕ) (hi : i ∉ A) (s : ℝ) (f : ℝ → ℝ) :
    moment N (insert i A) s f =
      (1-s) * moment N A s f + s * moment N A s (fun x => f (x + if i < N then 1 else 0)) := by
  unfold moment
  rw [Finset.sum_powerset_insert hi, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro S hS
    have hc := Finset.card_le_card (Finset.mem_powerset.mp hS)
    rw [weight,weight,Finset.card_insert_of_notMem hi,
      show A.card + 1 - S.card = A.card - S.card + 1 by omega,pow_succ]
    ring
  · apply Finset.sum_congr rfl
    intro S hS
    have hi' : i ∉ S := fun h => hi (Finset.mem_powerset.mp hS h)
    rw [pending_insert N hi',weight,weight,Finset.card_insert_of_notMem hi,
      Finset.card_insert_of_notMem hi',Nat.add_sub_add_right,pow_succ]
    ring

private lemma moment_one (N : ℕ) (A : State) (s : ℝ) : moment N A s (fun _ => 1) = 1 := by
  induction A using Finset.induction_on with
  | empty => simp [moment,weight]
  | insert _ _ hi ih => rw [insert_moment N hi,ih]; ring

private lemma linear (N : ℕ) (A : State) (s b : ℝ) :
    moment N A s (fun x => x+b) = pending N A * s + b := by
  induction A using Finset.induction_on generalizing b with
  | empty => simp [moment,weight,pending]
  | insert _ _ hi ih =>
    rw [insert_moment N hi,pending_insert N hi,ih]
    simp only [add_assoc]
    rw [ih]
    ring

/-- Keeping an arbitrary shift b allows the two terms in insert_moment
to use the same induction hypothesis, with different shifts. -/
private lemma quadratic (N : ℕ) (A : State) (s b : ℝ) :
    moment N A s (fun x => (x+b)^2) =
      pending N A * s * (1-s) + (pending N A * s + b)^2 := by
  induction A using Finset.induction_on generalizing b with
  | empty => simp [moment,weight,pending]
  | insert i _ hi ih =>
    rw [insert_moment N hi,pending_insert N hi,ih]
    simp only [add_assoc]
    rw [ih]
    by_cases h : i < N <;> simp only [h,ite_true,ite_false] <;> ring

private lemma slot_count (hA : Finset.range N ⊆ A) : pending N A = N := by
  have he : A.filter (fun i => i < N) = Finset.range N := by
    ext i
    exact ⟨fun h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨hA h,Finset.mem_range.mp h⟩⟩
  rw [pending,he,Finset.card_range]

lemma mean (hA : Finset.range N ⊆ A) (s : ℝ) :
    ∑ S ∈ A.powerset, weight A S s * pending N S = N*s := by
  simpa only [moment,slot_count hA,add_zero] using linear N A s 0

lemma variance (hA : Finset.range N ⊆ A) (s : ℝ) :
    ∑ S ∈ A.powerset, weight A S s * ((pending N S : ℝ) - N*s)^2 = N*s*(1-s) := by
  simpa [moment,slot_count hA,sub_eq_add_neg] using quadratic N A s (-(N*s))

lemma deviation (hA : Finset.range N ⊆ A) (hs : s ∈ Ioo (0:ℝ) 1) :
    ∑ S ∈ A.powerset, weight A S s * |(pending N S : ℝ) - N*s| ≤ √(N*s*(1-s)) := by
  have hw (S : State) : 0 ≤ weight A S s :=
    mul_nonneg (pow_nonneg hs.1.le _) (pow_nonneg (sub_pos.mpr hs.2).le _)
  have he (S : State) : (√(weight A S s))^2 = weight A S s := sq_sqrt (hw S)
  have hu : ∑ S ∈ A.powerset, weight A S s = 1 := by
    simpa [moment] using moment_one N A s
  have hh := Real.sum_mul_le_sqrt_mul_sqrt A.powerset
    (fun S => √(weight A S s)) (fun S => √(weight A S s) * |(pending N S : ℝ) - N*s|)
  simpa only [← mul_assoc,← sq,mul_pow,he,sq_abs,hu,sqrt_one,one_mul,variance hA] using hh

end Charge

/-- The expected positive extra rate is controlled by one standard
deviation of the pending count. The second-order term uses its mean. -/
theorem charge_le {A : State} {N : ℕ} {θ s : ℝ} (hA : Finset.range N ⊆ A)
    (hθ : 0 ≤ θ) (hs : s ∈ Ioo (0:ℝ) 1) :
    average A (charge N θ) s ≤ (1-exp (-θ))*√N*√((1-s)/s) + N*(θ^2/2) := by
  let β := 1-exp (-θ)
  have hp := hs.1
  have hq := sub_pos.mpr hs.2
  have hβ : 0 ≤ β := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hθ))
  have hb : β ≤ θ := by unfold β; linarith only [add_one_le_exp (-θ)]
  have hn : 0 ≤ β/s := div_nonneg hβ hp.le
  have hu (x : ℝ) : max (β*x/s-N*θ) 0 ≤ β/s * |x-N*s| := by
    apply max_le _ (mul_nonneg hn (abs_nonneg _))
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) hn)
    rw [mul_sub,show β/s * (N*s) = N*β by field_simp,div_mul_eq_mul_div]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)) _
  calc
    _ ≤ ∑ S ∈ A.powerset, ((β/s) * (weight A S s * |(pending N S : ℝ)-N*s|) +
          (θ^2/2/s) * (weight A S s * pending N S)) := by
      apply Finset.sum_le_sum
      intro S _
      have hw : 0 ≤ weight A S s := mul_nonneg (pow_nonneg hp.le _) (pow_nonneg hq.le _)
      apply le_trans (mul_le_mul_of_nonneg_left
        (add_le_add (hu (pending N S)) (le_refl ((pending N S : ℝ)/s * (θ^2/2)))) hw)
      exact le_of_eq (by ring)
    _ = (β/s) * (∑ S ∈ A.powerset, weight A S s * |(pending N S : ℝ)-N*s|) +
          N*(θ^2/2) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Charge.mean hA]
      congr 1
      field_simp
    _ ≤ β/s * √(N*s*(1-s)) + N*(θ^2/2) :=
      add_le_add (mul_le_mul_of_nonneg_left (Charge.deviation hA hs) hn) le_rfl
    _ = _ := by
      rw [sqrt_mul (by positivity),sqrt_mul (Nat.cast_nonneg N),sqrt_div hq.le]
      have h := sqrt_pos_of_pos hp
      change _ = β*√N*(√(1-s)/√s) + _
      congr 1
      field_simp
      rw [sq_sqrt hp.le]
      ring

end Sharp.PS.Flow
