module

public import ProphetSecretary.Proofs.FO.SmallCheckTop
public import Mathlib.Tactic.Linarith

/-! Interpretation of the four cumulative integer witnesses.
X, Y, Z handle prefixes and A the full integral. -/
@[expose] public section
open Real Set
namespace Sharp.FO.Small

variable {i j : ℕ}

theorem sums_step (hi : i < last) :
    sumX (i+1) = sumX i + massLo i*(top i+100*expHi i) ∧
    sumY (i+1) = sumY i + massLo i*100*(i+N)*expHi i ∧
    sumZ (i+1) = sumZ i + massLo i ∧
    sumA (i+1) = sumA i + top i * massHi i ∧
    (i+1+N)*expHi (i+1) ≤ (i+N)*expHi i ∧
    (i < 275 → rowR i ≤ rowR (i+1)) := by
  have h := verify_rows rows_ok i hi
  rw [rowCheck,Bool.and_eq_true] at h
  have hh := h.2
  simp only [sumsCheck,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq,Bool.or_eq_true] at hh
  rw [fastMassLo_eq hi.le,fastExpHi_eq hi.le,fastMassHi_eq hi.le,fastExpHi_eq hi,
    fastRowR_eq hi.le,fastRowR_eq hi] at hh
  obtain ⟨⟨⟨⟨⟨hx,hy⟩,hz⟩,ha⟩,hh⟩,hr⟩ := hh
  exact ⟨hx,hy,hz,ha,hh,fun h => hr.resolve_left (not_le.mpr h)⟩

theorem sumA_total : ∑ i ∈ Finset.range (last+1), top i * massHi i ≤ 21548271207093034812 * S := by
  have he (k : ℕ) (hk : k ≤ last) :
      ∑ i ∈ Finset.range k, top i * massHi i = sumA k := by
    induction k with
    | zero => rw [Finset.sum_range_zero]; decide +kernel
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (by omega), (sums_step hk).2.2.2.1]
  have step (k : ℕ) (hk : k ≤ last)
      (hs : sumA (k+1) = sumA k + top k * fastMassHi k) :
      ∑ i ∈ Finset.range (k+1), top i * massHi i = sumA (k+1) := by
    rw [Finset.sum_range_succ, he k hk, hs, fastMassHi_eq hk]
  exact (step last le_rfl sumA_last).trans_le aggregate_check

theorem B_decreasing (hij : j ≤ i) (hi : i ≤ last) :
    (i+N)*expHi i ≤ (j+N)*expHi j := by
  induction i,hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (sums_step hi).2.2.2.2.1.trans (ih (by omega))

theorem R_increasing (hij : i ≤ j) (hj : j ≤ 275) : rowR i ≤ rowR j := by
  induction j,hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    exact (ih (by omega)).trans ((sums_step (show k < last by unfold last; omega)).2.2.2.2.2 hj)

end Sharp.FO.Small
