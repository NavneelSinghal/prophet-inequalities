module

public import ProphetSecretary.Proofs.FO.SmallCheckBlock3
public import ProphetSecretary.Proofs.FO.SmallCheckLoss
public import ProphetSecretary.Proofs.FO.SmallColumn

/-! Final prefix-loss certificates of free-order.tex:2003–2024.
Each packed column either has the trivial upper bound one or supplies
a row strictly exceeding the bin's upper threshold. -/
@[expose] public section
open Real Set
namespace Sharp.FO.Small


namespace Prefix
variable {b j : ℕ}

theorem verified (hb : b ∈ Env.uppers) : queries b = true := by
  simp only [Env.uppers,Finset.mem_insert,Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact query11
  · exact query14
  · exact query16
  · exact query17
  · exact query18
  · exact query19
  · exact query20
  · exact query21
  · exact query22
  · exact query23
  · exact query24
  · exact query25
  · exact query26
  · exact query27
  · exact query29
  · exact query31
  · exact query35
  · exact query42
  · exact query57
  · exact query101
  · exact query254
  · exact query255

theorem strict_loss (hj : 0 < j) (hu : j ≤ 1535) (h : lossCheck b j = true) :
    startRow j ≤ endRow b j ∧ endRow b j ≤ last ∧ tHi (endRow b j) ≤ Env.v b j ∧
    ((j:ℤ)+1)*eps (b+1)*S < ((j:ℤ)+1)*bonus j +
      (cumulative j (endRow b j) - cumulative j (startRow j)) := by
  simp only [lossCheck,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨hl,hr⟩,hv⟩,he⟩ := h
  have hj' : j+1 ≤ last := (start_spec hj hu).1.trans (hl.trans hr)
  have hj'' : j ≤ last := by omega
  rw [fastTHi_eq hr] at hv
  rw [fastRowR_eq hj'',fastExpLo_eq hj',fastMassLo_eq hj''] at he
  rw [show (if j < 275 then massLo j*(top j-rowR j) else 0) = bonus j from rfl] at he
  refine ⟨hl,hr,hv,?_⟩
  have hi := Int.ofNat_le.mpr he
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at hi
  unfold cumulative F
  linarith only [hi]

end Prefix

theorem columns_bound (hg : root ∈ Ioo (0.74544032:ℝ) 0.74544034) :
    ∀ b ∈ Env.uppers, ∀ j ≤ last, 0 < j →
      ColumnBound grid grid cells j (edge N (b+1)) ((Env.v b j:ℝ)/S) := by
  intro b hb j hj hj'
  have h := verify_spec (Prefix.verified hb) j ⟨hj',Nat.lt_succ_of_le hj⟩
  simp only [query,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at h
  rcases h with h | ⟨hu,h⟩
  · exact Or.inl ((one_le_div Mass.S_pos).mpr (Nat.cast_le.mpr h))
  obtain ⟨hl,hr,hv,he⟩ := Prefix.strict_loss hj' hu h
  have hr' : 0 < endRow b j := hj'.trans_le ((Nat.le_succ j).trans
    ((Prefix.start_spec hj' hu).1.trans hl))
  refine column_of_sum hg hr' hr ?_ hv
  refine lt_of_lt_of_le ?_ (Prefix.loss_bound hg hj' hu hl hr)
  have he' : ((((j:ℤ)+1)*eps (b+1)*S : ℤ):ℝ) < (((j:ℤ)+1)*Prefix.bonus j +
      (Prefix.cumulative j (endRow b j) - Prefix.cumulative j (startRow j)) : ℤ) :=
    Int.cast_lt.mpr he
  simpa only [Int.cast_natCast,Int.cast_add,Int.cast_mul,Int.cast_one,Int.cast_sub] using he'

end Sharp.FO.Small
