module

public import ProphetSecretary.Proofs.FO.SmallCheckQueries
public import ProphetSecretary.Proofs.FO.SmallCheckSums
public import ProphetSecretary.Proofs.FO.SmallConcaveData
public import ProphetSecretary.Proofs.FO.SmallMaximum

/-! A direct bound on all prefix maxima left of a certified starting
row. Discrete concavity of F allows us to test a single endpoint for
the entire prefix, including all ties in the column values. -/
@[expose] public section
open Real Set
namespace Sharp.FO.Small


namespace Prefix
variable {i j k : ℕ}

def shift (i : ℕ) : ℤ := 100*((i:ℤ)+N)*expHi i
def penalty (j i : ℕ) : ℤ :=
  ((j:ℤ)+1)*((top i:ℤ)+100*expHi i-100) - F j - shift i

theorem start_spec (hj : 0 < j) (hu : j ≤ 1535) :
    j+1 ≤ startRow j ∧ startRow j ≤ last ∧
    F j + shift (startRow j) ≤ ((j:ℤ)+1)*(F j - F (j-1)) := by
  have h := starts_ok hj hu
  simp only [startsOK,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨hl,hh⟩,h⟩ := h
  have hj' := hl.trans hh
  have hk : j-1 ≤ last := by omega
  rw [fastExpHi_eq hh,fastRowR_eq hk,fastExpLo_eq hj',fastRowR_eq (by omega : j ≤ last),
    fastExpLo_eq (by omega : j ≤ last)] at h
  refine ⟨hl,hh,?_⟩
  have hz := Int.ofNat_le.mpr h
  simp only [F,shift,Nat.cast_add,Nat.cast_sub hj,Nat.cast_one,Nat.cast_mul,
    Nat.cast_ofNat,Nat.sub_add_cancel hj] at hz ⊢
  linarith only [hz]

theorem prefix_slope (hj : 0 < j) (hu : j ≤ 1535)
    (hi : i < last) (hl : startRow j ≤ i) (hk : k ≤ j) :
    ((j:ℤ)+1) * (F k + shift i) ≤ ((k:ℤ)+1) * (F j + shift i) := by
  have ht := F_tangent hk hj (by omega)
  have he := (start_spec hj hu).2.2
  have hb : shift i ≤ shift (startRow j) := by
    have hh := B_decreasing hl hi.le
    rw [shift,shift,mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (by norm_num)
  have h : F j + shift i ≤ ((j:ℤ)+1)*(F j-F (j-1)) := by linarith only [he,hb]
  linarith only [mul_le_mul_of_nonneg_left ht (by omega : 0 ≤ (j:ℤ)+1),
    mul_le_mul_of_nonneg_left h (by omega : 0 ≤ (j:ℤ)-k)]

theorem penalty_le (hj : 0 < j) (hu : j ≤ 1535)
    (hi : i < last) (hl : startRow j ≤ i) (hk : k ≤ j) :
    penalty j i ≤ ((j:ℤ)+1)*((top i:ℤ)+offset-entry i k) := by
  have hh : k < i := by have := (start_spec hj hu).1; omega
  have he := entry_left hi hh
  have hm := prefix_slope hj hu hi hl hk
  unfold penalty shift at *
  apply le_of_mul_le_mul_left _ (by omega : 0 < (k:ℤ)+1)
  linarith only [hm,mul_le_mul_of_nonneg_left he (by omega : 0 ≤ (j:ℤ)+1)]

theorem diagonal_le (hi : i ≤ 275) (hk : k ≤ i) :
    entry i k ≤ rowR i + offset := by
  have hh : i < last := by unfold last; omega
  rw [entry,ite_eq_left hh,ite_eq_left (hk.trans_lt hh)]
  exact (Nat.sub_le _ _).trans (Nat.add_le_add_right (R_increasing hk hi) _)

theorem top_ge (hi : i < last) : rowR i ≤ top i := by
  have h := row_upper i hi i hi.le
  simpa [entry,hi,gapD] using h

/-- At each row, convert a uniform bound on the integer entries to the
corresponding bound on the real difference between prefix maxima. -/
theorem prefix_real {d : ℤ} (hi : i ≤ last)
    (h : ∀ k ≤ j, d ≤ ((j:ℤ)+1)*((top i:ℤ)+offset-entry i k)) :
    (d:ℝ) ≤ ((j:ℝ)+1)*S*(prefixMax cells i last - prefixMax cells i j) := by
  have hS := Mass.S_pos
  have hpos : 0 < ((j:ℝ)+1)*S := by positivity
  rw [prefixMax_top hi,← div_le_iff₀' hpos,le_sub_comm]
  refine csSup_le ⟨_,⟨0,Nat.zero_le j,rfl⟩⟩ ?_
  rintro _ ⟨k,hk,rfl⟩
  have hd : (d:ℝ) ≤ (((j:ℤ)+1)*((top i:ℤ)+offset-entry i k) : ℤ) := Int.cast_le.mpr (h k hk)
  simp only [Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_natCast,Int.cast_sub] at hd
  have aux (a b c d t s : ℝ) (ht : 0 < t) (hs : 0 < s) (h : d ≤ t*(a+b-c)) :
      (c-b)/s ≤ a/s - d/(t*s) := by field_simp; linarith
  exact aux _ _ _ _ _ _ (by positivity) hS hd

end Prefix
end Sharp.FO.Small
