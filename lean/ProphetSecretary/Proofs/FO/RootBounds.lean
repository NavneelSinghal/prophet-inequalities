module

public import ProphetSecretary.Proofs.FO.RootLog
public import ProphetSecretary.Proofs.FO.Quadrature

@[expose] public section
noncomputable section
open Real Set

namespace Sharp.FO.Quad

lemma ceil_bound (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a:ℝ)/b ≤ (((a+b-1)/b:ℕ):ℝ) := by
  apply (div_le_iff₀ (by positivity)).mpr
  have h := Nat.lt_mul_div_succ (a+b-1) hb
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm b] at h
  exact_mod_cast (show a ≤ (a+b-1)/b*b by omega)

def exactDivisor (g u : ℕ) :=
  ((K:ℝ)-g)*S*S + (g:ℝ)*u*(S + -(S:ℝ)*log ((u:ℝ)/S))

lemma div_bounds {u g : ℕ} (hu : u ≤ S) (h : u = 0 ∨ S ≤ u * 2^17) (hg : g < K) :
    exactDivisor g u ∈ Icc (divisor g u (logLow u):ℝ) (divisor g u (logHigh u):ℝ) := by
  unfold exactDivisor divisor
  rw [Nat.cast_add, Nat.cast_add _ (_*_)]
  simp only [Nat.cast_mul, Nat.cast_sub hg.le, Nat.cast_add]
  rcases h with rfl | h
  · simp
  · have hh := log_bounds hu h
    exact ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hh.1)
      (by positivity)), add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl hh.2) (by positivity))⟩

lemma div_pos {g : ℕ} (hg : g < K) (u z : ℕ) : 0 < divisor g u z :=
  Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt hg) (by decide)) (by decide)) _

lemma density_scaled {u g : ℕ} (hu : u ≤ S) :
    (S:ℝ)*density (g/K) (u/S) = (g:ℝ)*S^3 / exactDivisor g u := by
  have h : (u:ℝ)/S ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one spos).mpr (by exact_mod_cast hu)⟩
  rw [density_eq h]
  have hk : (0:ℝ) < K := by norm_num [K]
  have hs := spos
  have hd : 1 - (g:ℝ)/K + (g:ℝ)/K*(u/S-u/S*log (u/S)) =
      exactDivisor g u / ((K:ℝ)*S^2) := by
    unfold exactDivisor
    field_simp
    ring
  rw [hd, div_div_eq_mul_div, ← mul_div_assoc, div_mul_eq_mul_div]
  field_simp

lemma upper_bound {u : ℕ} (hu : u ≤ S) (h : u = 0 ∨ S ≤ u * 2^17) :
    (S:ℝ)*density 0.74544032 (u/S) ≤ upper u := by
  have hg : 74544032 < K := by decide
  have hd := div_pos hg u (logLow u)
  rw [show (0.74544032:ℝ) = ((74544032:ℕ):ℝ)/K by norm_num [K], density_scaled hu]
  apply le_trans _ (ceil_bound (74544032*S^3) hd)
  rw [Nat.cast_mul, Nat.cast_pow]
  exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hd) (div_bounds hu h hg).1

lemma lower_bound {u : ℕ} (hu : u ≤ S) (h : S ≤ u * 2^17) :
    (lower u:ℝ) ≤ (S:ℝ)*density 0.74544034 (u/S) := by
  have hg : 74544034 < K := by decide
  have hd := div_pos hg u (logLow u)
  have he := div_bounds hu (.inr h) hg
  rw [show (0.74544034:ℝ) = ((74544034:ℕ):ℝ)/K by norm_num [K], density_scaled hu]
  apply le_trans (floor_bounds (74544034*S^3) (div_pos hg u (logHigh u))).1
  rw [Nat.cast_mul, Nat.cast_pow]
  exact div_le_div_of_nonneg_left (by positivity)
    (lt_of_lt_of_le (by exact_mod_cast hd) he.1) he.2

lemma node_le {i : ℕ} (hi : i ≤ 2*N) : node i ≤ S :=
  (Nat.mul_le_mul_right _ hi).trans (by decide)

lemma node_ge {i : ℕ} (hi : 0 < i) : S ≤ node i * 2^17 := by
  have h : S = node 1 * 2^17 := by decide
  exact le_trans h.le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hi))

lemma node_eq (i : ℕ) : (node i:ℝ)/S = (i:ℝ)/(2*N) := by
  rw [node, Nat.cast_mul]
  norm_num [S, N]
  ring

lemma trap_cell {i : ℕ} (hi : i < N) :
    (S:ℝ) * (density 0.74544032 ((i:ℝ)/N) + density 0.74544032 (((i:ℝ)+1)/N)) ≤ trap i := by
  have h (j : ℕ) (hj : j ≤ N) :
      (S:ℝ)*density 0.74544032 ((j:ℝ)/N) ≤ upper (node (2*j)) := by
    have hu := upper_bound (node_le (i := 2*j) (by omega))
      (by by_cases h : j = 0
          · exact Or.inl (by simp [h, node])
          · exact Or.inr (node_ge (by omega)))
    rw [node_eq, Nat.cast_mul, Nat.cast_ofNat, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
      at hu
    exact hu
  have h' := h (i+1) hi
  rw [Nat.cast_add, Nat.cast_one] at h'
  rw [trap, Nat.cast_add, mul_add]
  exact add_le_add (h i hi.le) h'

lemma mid_cell {i : ℕ} (hi : i < N) :
    (mid i:ℝ) ≤ (S:ℝ) * density 0.74544034 ((2*(i:ℝ)+1)/(2*N)) := by
  have h := lower_bound (node_le (i := 2*i+1) (by omega)) (node_ge (by omega))
  rw [node_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
  exact h

lemma block_eq (v : ℕ → ℕ) (k i : ℕ) :
    block v k i = ∑ j ∈ Finset.range (2^k), v (i+j) := by
  induction k generalizing i with
  | zero => simp [block]
  | succ k ih =>
    rw [block, ih, ih, pow_succ, mul_two, Finset.sum_range_add]
    simp only [Nat.add_assoc]

lemma block_zero (v : ℕ → ℕ) :
    (block v 16 0:ℝ) = ∑ i ∈ Finset.range N, (v i:ℝ) := by
  simp only [block_eq, Nat.zero_add, Nat.cast_sum]
  rfl

lemma trap_sign (hc : block trap 16 0 < 2*N*S) : J 0.74544032 < 1 := by
  have h := (quadrature (g := 0.74544032) (by norm_num) (n := N) (by decide)).2
  have hh := mul_le_mul_of_nonneg_left h spos.le
  rw [Finset.mul_sum] at hh
  have H := hh.trans (Finset.sum_le_sum (fun i hi => trap_cell (Finset.mem_range.mp hi)))
  rw [← block_zero] at H
  have hp : (0:ℝ) < S*(2*(N:ℝ)) := mul_pos spos (by norm_num [N])
  apply lt_of_mul_lt_mul_left _ hp.le
  rw [mul_one, mul_assoc]
  apply H.trans_lt
  rw [mul_comm (S:ℝ)]
  exact_mod_cast hc

lemma mid_sign (hc : N*S < block mid 16 0) : 1 < J 0.74544034 := by
  have h := (quadrature (g := 0.74544034) (by norm_num) (n := N) (by decide)).1
  have hh := mul_le_mul_of_nonneg_left h spos.le
  rw [Finset.mul_sum] at hh
  have H := (Finset.sum_le_sum (fun i hi => mid_cell (Finset.mem_range.mp hi))).trans hh
  rw [← block_zero] at H
  have hp : (0:ℝ) < S*(N:ℝ) := mul_pos spos (by norm_num [N])
  apply lt_of_mul_lt_mul_left _ hp.le
  rw [mul_one, mul_assoc]
  apply lt_of_lt_of_le _ H
  rw [mul_comm (S:ℝ)]
  exact_mod_cast hc

end Sharp.FO.Quad
