module

public import ProphetSecretary.Proofs.Games.TrialRestorePay
public import ProphetSecretary.Proofs.Games.TrialRestoreLimit

/-! The stream occupies source zero, with each active label i occupying
source i+1. For a finite active set the trial sum is exactly this finite
sum and the per-source lower bounds can be added. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Restore

variable {G R F : Game} {σ : ℕ → Law}

theorem sigma_int (h : G.restores F σ) {j : ℕ} (hj : j ∈ F.indices) :
    Integrable id (σ j) := (Trial.RestoreLimit.sigma_int h hj).2

theorem pay_sum (h : G.restores F σ) (hr : R.finiteUnit) (ha : R.active = F.active)
    {A : Finset ℕ} (hA : (A : Set ℕ) = F.active) :
    R.expiryProb * F.Tadd σ ≤ Trial.pay R R F 0 (Flow.gain (σ 0)) +
      ∑ i ∈ A, Trial.pay R R F (i+1) (Flow.gain (σ (i+1))) := by
  let s := insert 0 (A.image Nat.succ)
  have he : F.indices = (s : Set ℕ) := by
    rw [Game.indices,← hA]
    simp only [s,Finset.coe_insert,Finset.coe_image]
  let p := fun j => Trial.pay R R F j (Flow.gain (σ j))
  have hp : ∑ j ∈ s, p j = p 0 + ∑ i ∈ A, p (i+1) := by
    rw [show s = insert 0 (A.image Nat.succ) from rfl,Finset.sum_insert (by simp),
      Finset.sum_image Nat.succ_injective.injOn]
  change _ ≤ p 0 + ∑ i ∈ A, p (i+1)
  let e (j : ℕ) := ∫ x, (∫ t in (0:ℝ)..1, ∫ w, pos (x-F.W j t w) ∂F.sample) ∂σ j
  rw [← hp,Game.Tadd,Game.trialSum,he]
  change R.expiryProb * (∑' j : s, e j) ≤ _
  rw [Finset.tsum_subtype s e,Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  obtain ⟨hm,hi⟩ := Trial.RestoreLimit.sigma_int h (show j ∈ F.indices by rw [he]; exact hj)
  exact pay_lower hr h.2.1 ha j (σ j) hi

end Sharp.PS.Restore
