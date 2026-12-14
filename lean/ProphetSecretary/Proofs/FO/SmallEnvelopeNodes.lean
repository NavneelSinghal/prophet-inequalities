module

public import ProphetSecretary.Proofs.FO.SmallEnvelopeLines
public import ProphetSecretary.Proofs.FO.SmallTaylor

/-! The integer weights enclose the real node bounds of SmallBins.
Nat subtraction at an individual maximizing line can only raise a negative
numerator to zero. The tail column guarantees a nonnegative maximum. -/
@[expose] public section
noncomputable section
namespace Sharp.FO.Small.Env

lemma Npos : 0 < (N:ℝ) := by norm_num [N]
lemma Spos : 0 < (S:ℝ) := by norm_num [S]

lemma node_scaled (i : ℕ) : node N i = (nodeInt i:ℝ) / S := by
  norm_num [nodeInt,N,node,S]
  ring

lemma eps_scaled (i : ℕ) : edge N i = (eps i:ℝ) / S := by
  norm_num [edge,eps,N,S,node]
  ring

lemma node_le {i : ℕ} (hi : i ≤ N) : nodeInt i ≤ S :=
  (node_mono hi).trans (by decide : nodeInt N ≤ S)

lemma shifted_column {r z : Grid} {A : ℕ → ℕ → ℝ} {e e' b b' : ℝ} {j : ℕ}
    (h : ColumnBound r z A j e b) (he : e' ≤ e) (hb : b ≤ b') :
    ColumnBound r z A j e' b' := by
  rcases h with h | ⟨k,hk,h1,h2⟩
  · exact .inl (h.trans hb)
  · exact .inr ⟨k,hk,h1.trans hb,he.trans_lt h2⟩

def w (data best i : ℕ) := (weight data best i:ℝ) / S

namespace Verified
variable {data best m : ℕ} (h : Verified data best m)
include h

lemma rounded_line (i : ℕ) (hi : i ≤ N) :
    line data i (index best i) ≤
      (ceilDiv (N*(column data (index best i)-nodeInt i)) (index best i):ℝ) / N := by
  let j := index best i
  have hj : 0 < j := (h.idx i hi).1
  unfold line
  rw [div_le_div_iff₀ (by exact_mod_cast hj : (0:ℝ) < j) Npos, mul_comm]
  apply le_trans _ (ceilDiv_bound _ _ hj)
  rw [Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ Npos.le
  exact sub_le_iff_le_add.mpr (by exact_mod_cast (show column data j ≤ column data j - nodeInt i + nodeInt i by omega))

lemma to_real {i j : ℕ} (hi : i ≤ N) (hj : 0 < j) (hj' : j ≤ m)
    (hu : weight data best i =
      ceilDiv (N*(column data (index best i)-nodeInt i)) (index best i)) :
    (column data j:ℝ)/S - node N i ≤ grid.x j * w data best i := by
  have hh := (h.maximum i hi j hj hj').trans (h.rounded_line i hi)
  rw [← hu,line,div_le_div_iff₀ (by exact_mod_cast hj : (0:ℝ) < j) Npos] at hh
  rw [node_scaled,w,← sub_div]
  change _ ≤ (j:ℝ)/N * _
  have hn := Npos.ne'
  have hs := Spos.ne'
  field_simp
  linarith only [hh]

lemma nodes (e : ℝ) (cols : ∀ j ≤ last, 0 < j →
    ColumnBound grid grid cells j e ((read data j:ℝ)/S)) (i : ℕ) (hi : i ≤ N) :
    Node grid grid cells e (node N i) (w data best i) := by
  have hw : 0 ≤ w data best i := div_nonneg (Nat.cast_nonneg _) Spos.le
  by_cases cap : S-nodeInt i ≤ ceilDiv
      (N*(column data (index best i)-nodeInt i)) (index best i)
  · left
    rw [node_scaled,w,weight,min_eq_left cap,Nat.cast_sub (node_le hi),sub_div,div_self Spos.ne']
  have hu : weight data best i = _ := min_eq_right (not_le.mp cap).le
  right
  refine ⟨hw,?_,?_⟩
  · apply le_trans _ (h.to_real hi (by decide : 0 < 1) h.lastPos hu)
    apply sub_le_sub_right
    have hc : S/N ≤ column data 1 := by simp [column]
    refine le_trans ?_ (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) Spos.le)
    norm_num [grid,S,N]
  · intro j hj hj'
    rcases le_total j m with hl | hl
    · have hcol : read data j ≤ column data j := by unfold column; split <;> simp
      refine ⟨_,cols j hj hj',?_⟩
      exact (sub_le_sub_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcol) Spos.le) _).trans
        (h.to_real hi hj' hl hu)
    · refine ⟨1,.inl le_rfl,?_⟩
      have hh := h.to_real hi h.lastPos le_rfl hu
      rw [h.tail,div_self Spos.ne'] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hl) Npos.le) hw)

end Verified
end Sharp.FO.Small.Env
