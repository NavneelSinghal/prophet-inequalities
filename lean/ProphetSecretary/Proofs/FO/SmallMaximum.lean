module

public import ProphetSecretary.Proofs.FO.SmallRow
public import ProphetSecretary.Proofs.FO.SmallCheckTop
public import ProphetSecretary.Proofs.FO.SmallMass

/-! Upper sum for the unrestricted integral, free-order.tex:1990–1998.
The last row has height one, and on every finite row the true scaled
maximum equals the entry at the checked maximizing column. -/
@[expose] public section
noncomputable section
open Real Set
namespace Sharp.FO.Small

theorem prefixMax_top {i : ℕ} (hi : i ≤ last) : prefixMax cells i last = (top i:ℝ)/S := by
  obtain ⟨he,hj⟩ := top_witness hi
  refine le_antisymm ?_ ?_
  · unfold prefixMax
    refine csSup_le ⟨_,⟨winner i,hj,rfl⟩⟩ ?_
    rintro _ ⟨j,hj',rfl⟩
    have hu : entry i j ≤ top i + offset := by
      rcases hi.eq_or_lt with rfl | hi'
      · rw [entry,ite_eq_right (lt_irrefl _),top_last,add_comm]
      exact row_upper i hi' j hj'
    unfold cells
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr (by exact_mod_cast hu)) (Nat.cast_nonneg _)
  · refine le_trans (le_of_eq ?_) (Loss.le_prefix cells i hj)
    rw [cells,he,Nat.cast_add,add_sub_cancel_right]

theorem full_bound_of_sum (hg : root ∈ Ioo (0.74544032:ℝ) 0.74544034)
    (hs : ∑ i ∈ Finset.range (last+1), top i * massHi i ≤ 21548271207093034812 * S) :
    full grid grid cells ≤ 0.21548271207093034812 := by
  calc
    _ ≤ ∑ i ∈ Finset.range (last+1), ((top i*massHi i:ℕ):ℝ)/(S*S) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      change prefixMax cells i last * mass grid i ≤ _
      rw [prefixMax_top hi',Nat.cast_mul,← div_mul_div_comm]
      exact mul_le_mul_of_nonneg_left (massHi_ge hg hi') (by positivity)
    _ ≤ _ := by
      rw [← Finset.sum_div,← Nat.cast_sum]
      apply le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity))
      norm_num [S]

end Sharp.FO.Small
