module

public import ProphetSecretary.Proofs.FO.SmallCheckRows
public import ProphetSecretary.Proofs.FO.SmallFast
public import ProphetSecretary.Proofs.FO.SmallEntry

/-! The row witnesses attain the proposed height in units of S.
The rows from 0 to 274 peak one slot to the right of the diagonal.
At this adjacent slot the signed rounding gives a zero loss. -/
@[expose] public section
open Real Set
namespace Sharp.FO.Small


theorem top_eq {i : ℕ} (hi : i < last) : entry i (winner i) = top i + offset := by
  have h := verify_rows rows_ok i hi
  rw [rowCheck,Bool.and_eq_true] at h
  have hw := h.1
  simp only [winnerCheck,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at hw
  obtain ⟨⟨hj,hji⟩,he⟩ := hw
  have hj' : winner i < last := hj
  rw [fastRowR_eq hj'.le,fastExpLo_eq hj,fastExpHi_eq hi.le] at he
  rw [entry,ite_eq_left hi,ite_eq_left hj',gapD]
  by_cases h : winner i < i
  · rw [ite_eq_left h,gapAt,ite_eq_left (show winner i+1 < i+N by unfold N; omega)]
    rwa [ite_eq_left h] at he
  rw [ite_eq_right h] at he ⊢
  by_cases h' : i < winner i
  · have hh : winner i = i+1 := by omega
    have hc : expLo (i+1) ≤ expHi (i+1) := by
      exact_mod_cast ((exp_bounds (i+1)).1.trans (exp_bounds (i+1)).2)
    have hz : gapAt (i+1) (winner i) = 0 := by
      rw [hh,gapAt,ite_eq_left (show i+1 < i+1+N by unfold N; omega),
        Nat.add_sub_cancel_left,Nat.sub_eq_zero_of_le (Nat.mul_le_mul_left N hc),Nat.zero_div]
    rwa [ite_eq_left h',hz]
  · rwa [ite_eq_right h']

theorem top_last : top last = S := by decide +kernel

theorem top_witness {i : ℕ} (hi : i ≤ last) :
    entry i (winner i) = top i + offset ∧ winner i ≤ last := by
  rcases hi.eq_or_lt with rfl | hi
  · rw [entry,ite_eq_right (lt_irrefl _),top_last,add_comm]
    exact ⟨rfl,by decide +kernel⟩
  exact ⟨top_eq hi,winner_mem hi⟩

end Sharp.FO.Small
