module

public import ProphetSecretary.Proofs.FO.SmallCheckPrefix

/-! Summing the certified prefix losses (free-order.tex:2003–2024).
Before the starting row all losses are nonnegative. For columns below
275 we also retain the positive contribution from the diagonal row.
The remaining estimate is a linear combination of X, Y, Z. -/
@[expose] public section
open Real Set
namespace Sharp.FO.Small


namespace Prefix
variable {i j r : ℕ}

noncomputable def term (j i : ℕ) :=
  (prefixMax cells i last - prefixMax cells i j)*mass grid i

def cumulative (j r : ℕ) : ℤ :=
  ((j:ℤ)+1)*sumX r - sumY r - (((j:ℤ)+1)*100+F j)*sumZ r

def bonus (j : ℕ) := if j < 275 then massLo j*(top j-rowR j) else 0

lemma cumulative_step (j : ℕ) (hi : i < last) :
    cumulative j (i+1) = cumulative j i + (massLo i : ℤ)*penalty j i := by
  obtain ⟨hx,hy,hz,_⟩ := sums_step hi
  rw [cumulative,cumulative,hx,hy,hz,penalty,shift]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma term_nonneg (hg : root ∈ Ioo (0.74544032:ℝ) 0.74544034)
    (hj : j ≤ last) (i : ℕ) : 0 ≤ term j i :=
  mul_nonneg (sub_nonneg.mpr (Loss.prefix_mono cells i hj)) (Mass.mass_nn hg i)

lemma term_lower (hg : root ∈ Ioo (0.74544032:ℝ) 0.74544034)
    (hj : j ≤ last) (hi : i < last) {d : ℤ}
    (h : ∀ k ≤ j, d ≤ ((j:ℤ)+1)*((top i:ℤ)+offset-entry i k)) :
    (((massLo i:ℤ)*d:ℤ):ℝ) ≤ ((j:ℝ)+1)*S^2 * term j i := by
  have hs := Mass.S_pos
  have ht := mul_nonneg (mul_nonneg (show 0 ≤ ((j:ℝ)+1) by positivity) hs.le)
    (sub_nonneg.mpr (Loss.prefix_mono cells i hj))
  rw [Int.cast_mul,Int.cast_natCast]
  refine le_trans (mul_le_mul_of_nonneg_left (prefix_real hi.le h) (Nat.cast_nonneg _)) ?_
  refine (mul_le_mul_of_nonneg_right (massLo_scaled hg hi) ht).trans_eq ?_
  unfold term
  ring

lemma diagonal (hg : root ∈ Ioo (0.74544032:ℝ) 0.74544034)
    (hj : j < last) :
    ((j:ℝ)+1)*bonus j ≤ ((j:ℝ)+1)*S^2 * term j j := by
  by_cases hh : j < 275
  · have h (k : ℕ) (hk : k ≤ j) :
        ((j:ℤ)+1)*((top j:ℤ)-rowR j) ≤ ((j:ℤ)+1)*((top j:ℤ)+offset-entry j k) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hd : (entry j k:ℤ) ≤ (rowR j:ℤ) + offset := by exact_mod_cast diagonal_le hh.le hk
      linarith only [hd]
    refine le_trans (le_of_eq ?_) (term_lower hg hj.le hj h)
    rw [bonus,ite_eq_left hh,Nat.cast_mul,Nat.cast_sub (top_ge hj)]
    simp only [Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_sub,Int.cast_natCast]
    ring
  · rw [bonus,ite_eq_right hh,Nat.cast_zero,mul_zero]
    exact mul_nonneg (by positivity) (term_nonneg hg hj.le j)

lemma loss_bound (hg : root ∈ Ioo (0.74544032:ℝ) 0.74544034)
    (hj : 0 < j) (hu : j ≤ 1535) (hl : startRow j ≤ r) (hr : r ≤ last) :
    ((j:ℝ)+1)*bonus j + ((cumulative j r:ℝ) - cumulative j (startRow j)) ≤
      ((j:ℝ)+1)*S^2 * ∑ i ∈ Finset.range r, term j i := by
  have hj' : j < startRow j := (start_spec hj hu).1
  have hj'' : j < last := by unfold last; omega
  induction r, hl using Nat.le_induction with
  | base =>
    rw [sub_self,add_zero]
    refine (diagonal hg hj'').trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Finset.single_le_sum (fun i _ => term_nonneg hg hj''.le i) (Finset.mem_range.mpr hj')
  | succ k hk ih =>
    have h := term_lower hg hj''.le hr (fun _ hw => penalty_le hj hu hr hk hw)
    have h' := ih (by omega)
    rw [cumulative_step j hr,Int.cast_add,Finset.sum_range_succ,mul_add]
    linarith only [h,h']

end Prefix
end Sharp.FO.Small
