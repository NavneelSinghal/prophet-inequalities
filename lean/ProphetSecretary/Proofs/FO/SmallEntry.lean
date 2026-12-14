module

public import ProphetSecretary.Proofs.FO.SmallConcave
public import ProphetSecretary.Proofs.FO.SmallTaylor

/-! Removing the integer division in entry by multiplying through by the
column index. The extra 100 units account for flooring the loss. -/
@[expose] public section
open Real
namespace Sharp.FO.Small

lemma expLo_bound (i : ℕ) : expLo i ≤ S := by
  have he := (exp_bounds i).1.trans (mul_le_of_le_one_right (Nat.cast_nonneg S)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (grid_nn i))))
  exact_mod_cast he

lemma gap_floor (k h e : ℕ) (hh : 0 < h)
    (he : e = if h < k+N then expHi k else expLo k) :
    (N:ℤ)*expLo h + ((h:ℤ)-(k+N:ℤ))*e ≤ (h:ℤ)*(gapAt k h+1:ℤ) := by
  subst e
  have hd (x : ℕ) : (x:ℤ) ≤ (h:ℤ)*((x/h:ℕ)+1:ℤ) := by
    exact_mod_cast (Nat.lt_mul_div_succ x hh).le
  unfold gapAt
  split
  · next hb =>
      refine le_trans ?_ (hd _)
      have ht (x y : ℕ) : (x:ℤ) - y ≤ ((x-y:ℕ):ℤ) := by omega
      refine le_trans (le_of_eq ?_) (ht _ _)
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hb.le,Nat.cast_add]
      ring
  · next hb =>
      refine le_trans (le_of_eq ?_) (hd _)
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (le_of_not_gt hb),Nat.cast_add]

lemma gap_small (k h : ℕ) (hh : 0 < h) : 100*gapAt k h ≤ offset := by
  have hn := expLo_bound h
  have hk := expLo_bound k
  have hi : N*S ≤ N*S*h := Nat.le_mul_of_pos_right _ hh
  have hu : gapAt k h ≤ (N+1)*S := by
    apply (Nat.le_of_mul_le_mul_right _ hh)
    unfold gapAt
    split
    · exact (Nat.div_mul_le_self _ _).trans ((Nat.sub_le _ _).trans
        ((Nat.mul_le_mul_left N hn).trans (hi.trans (by nlinarith))))
    · refine (Nat.div_mul_le_self _ _).trans ?_
      have hs := Nat.mul_le_mul (Nat.sub_le h (k+N)) hk
      have hh' := Nat.mul_le_mul_left N hn
      nlinarith
  exact (Nat.mul_le_mul_left _ hu).trans (by decide)

lemma mult_entry {i j k h e : ℕ} (hi : i < last) (hj : j < last) (hh : 0 < h)
    (hgap : gapD i j = gapAt k h) (he : e = if h < k+N then expHi k else expLo k) :
    (h:ℤ)*entry i j ≤ (h:ℤ)*(offset+100-100*(e:ℤ)) +
      ((h:ℤ)*rowR j-100*(N:ℤ)*expLo h) + 100*((k:ℤ)+N)*e := by
  have hsub := (gap_small k h hh).trans (Nat.le_add_left _ (rowR j))
  rw [entry,ite_eq_left hi,ite_eq_left hj,hgap,Nat.cast_sub hsub,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [gap_floor k h e hh he]

theorem entry_left {i j : ℕ} (hi : i < last) (hji : j < i) :
    ((j:ℤ)+1)*entry i j ≤ ((j:ℤ)+1)*(offset+100-100*(expHi i:ℤ)) + F j +
      100*((i:ℤ)+N)*expHi i := by
  have he : j+1 < i+N := by unfold N; omega
  have hh := mult_entry (k := i) (e := expHi i) hi (hji.trans hi) (Nat.succ_pos j)
    (by simp [gapD,hji]) (by rw [ite_eq_left he])
  simpa only [F,Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one] using hh

theorem entry_right {i j : ℕ} (hj : j < last) (hij : i < j) (h : j < (i+1)+N) :
    (j:ℤ)*entry i j ≤ (j:ℤ)*(offset+100-100*(expHi (i+1):ℤ)) + F₂ j +
      100*((i:ℤ)+1+N)*expHi (i+1) := by
  have hh := mult_entry (k := i+1) (e := expHi (i+1)) (hij.trans hj) hj
    (Nat.zero_le i |>.trans_lt hij) (by simp [gapD,hij,hij.not_gt]) (by rw [ite_eq_left h])
  simpa only [F₂,Nat.cast_add,Nat.cast_one] using hh

theorem entry_right_far {i j : ℕ} (hj : j < last) (hij : i < j) (h : (i+1)+N ≤ j) :
    (j:ℤ)*entry i j ≤ (j:ℤ)*(offset+100-100*(expLo (i+1):ℤ)) + F₂ j +
      100*((i:ℤ)+1+N)*expLo (i+1) := by
  have hh := mult_entry (k := i+1) (e := expLo (i+1)) (hij.trans hj) hj
    (Nat.zero_le i |>.trans_lt hij) (by simp [gapD,hij,hij.not_gt]) (by rw [ite_eq_right h.not_gt])
  simpa only [F₂,Nat.cast_add,Nat.cast_one] using hh

end Sharp.FO.Small
