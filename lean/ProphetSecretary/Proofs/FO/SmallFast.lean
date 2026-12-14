module

public import ProphetSecretary.Proofs.FO.SmallFastProof

@[expose] public section

namespace Sharp.FO.Small

theorem fastExpLo_eq {i : ℕ} (hi : i ≤ last) : fastExpLo i = expLo i := by
  have h := table_checked i hi
  simp only [tableCheck, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1

theorem fastExpHi_eq {i : ℕ} (hi : i ≤ last) : fastExpHi i = expHi i := by
  have h := table_checked i hi
  simp only [tableCheck, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.2

theorem fastRowR_eq {i : ℕ} (hi : i ≤ last) : fastRowR i = rowR i := by
  have h := table_checked i hi
  simp only [tableCheck, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.2

theorem fastMassLo_eq {i : ℕ} (hi : i ≤ last) : fastMassLo i = massLo i := by
  have h := table_checked i hi
  simp only [tableCheck, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.2

theorem fastMassHi_eq {i : ℕ} (hi : i ≤ last) : fastMassHi i = massHi i := by
  have h := table_checked i hi
  simp only [tableCheck, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

theorem fastTHi_eq {i : ℕ} (hi : i ≤ last) : fastTHi i = tHi i := by
  have h := table_checked i hi
  simp only [tableCheck, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

end Sharp.FO.Small
