module

public import ProphetSecretary.Proofs.FO.RootNumbers

/-!
Error analysis for the integer logarithm bounds in free-order.tex:1924–1941.
The elementary logarithm series in Mathlib already bounds the remainder by
x^97/(1−x) for 0 ≤ x ≤ 1/2. Even this coarser estimate is less than 1/S.
-/
@[expose] public section
noncomputable section
open Real Set

namespace Sharp.FO.Quad

lemma spos : (0:ℝ) < S := by norm_num [S]

lemma floor_bounds (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a:ℝ)/b ∈ Icc ((a/b:ℕ):ℝ) (((a/b:ℕ):ℝ)+1) := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  refine ⟨(le_div_iff₀ hb').mpr ?_, (div_le_iff₀ hb').mpr ?_⟩
  · exact_mod_cast Nat.div_mul_le_self a b
  · rw [mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ a hb).le

lemma log_terms {x : ℕ} {t : ℝ} (ht : t = (x:ℝ)/S) (hx : t ∈ Icc (0:ℝ) (1/2))
    (n k v : ℕ) (hk : 0 < k) (hv : (S:ℝ)*t^k ∈ Icc (v:ℝ) (v+2:ℝ)) :
    ((S:ℝ) * ∑ i ∈ Finset.range n, t^(i+k) / ((i:ℝ)+k)) ∈
      Icc (terms x n k v : ℝ) ((terms x n k v:ℝ)+3*n) := by
  induction n generalizing k v with
  | zero => simp [terms]
  | succ n ih =>
    have hv' : (S:ℝ)*t^(k+1) ∈ Icc ((v*x/S:ℕ):ℝ) (((v*x/S:ℕ):ℝ)+2) := by
      have h := floor_bounds (v*x) (b := S) (by decide)
      rw [Nat.cast_mul, mul_div_assoc, ← ht] at h
      rw [pow_succ, ← mul_assoc]
      exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hv.1 hx.1),
        (mul_le_mul_of_nonneg_right hv.2 hx.1).trans (by linarith [h.2, hx.2])⟩
    have H := ih (k+1) (v*x/S) (Nat.succ_pos k) hv'
    have h := floor_bounds v hk
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have h₀ : (S:ℝ)*(t^k / k) ∈ Icc ((v/k:ℕ):ℝ) (((v/k:ℕ):ℝ)+3) := by
      rw [← mul_div_assoc]
      have h₂ : (2:ℝ)/k ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      exact ⟨h.1.trans (div_le_div_of_nonneg_right hv.1 (by positivity)),
        (div_le_div_of_nonneg_right hv.2 (by positivity)).trans (by rw [add_div]; linarith [h.2])⟩
    rw [terms, Finset.sum_range_succ', mul_add]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add,
      show ∀ i, i+1+k = i+(k+1) by omega] at H ⊢
    simp only [add_assoc, add_comm (1:ℝ) (k:ℝ)] at H ⊢
    constructor <;> linarith [h₀.1, h₀.2, H.1, H.2]

lemma loss_bounds {x : ℕ} (hx : 2*x ≤ S) :
    -(S:ℝ)*log (1-(x:ℝ)/S) ∈ Icc (loss x : ℝ) ((loss x:ℝ)+289) := by
  let t := (x:ℝ)/S
  have ht : t ∈ Icc (0:ℝ) (1/2) := by
    refine ⟨by unfold t; positivity, (div_le_iff₀ spos).mpr ?_⟩
    have : 2*(x:ℝ) ≤ S := by exact_mod_cast hx
    linarith
  have hlt : |t| < 1 := by rw [abs_of_nonneg ht.1]; linarith [ht.2]
  have hi : (S:ℝ)*t^1 ∈ Icc (x:ℝ) (x+2:ℝ) := by
    rw [pow_one, show (S:ℝ)*t = x by exact mul_div_cancel₀ _ spos.ne']
    simp
  have h := log_terms rfl ht 96 1 x (by decide) hi
  rw [← loss] at h
  simp only [Nat.cast_one, Nat.cast_ofNat] at h
  have hl := sum_le_hasSum (Finset.range 96)
    (fun i _ => div_nonneg (pow_nonneg ht.1 _) (by positivity))
    (Real.hasSum_pow_div_log_of_abs_lt_one hlt)
  have he := Real.abs_log_sub_add_sum_range_le hlt 96
  rw [abs_of_nonneg ht.1] at he
  have h₁ : t^(96+1) / (1-t) ≤ 1/(S:ℝ) := by
    apply le_trans (b := ((1:ℝ)/2)^(96+1)/(1-1/2))
    · exact div_le_div₀ (by positivity) (pow_le_pow_left₀ ht.1 ht.2 _) (by norm_num)
        (sub_le_sub_left ht.2 _)
    · norm_num [S]
  have hu := mul_le_mul_of_nonneg_left (abs_le.mp (he.trans h₁)).1 spos.le
  rw [mul_neg, mul_one_div, div_self spos.ne'] at hu
  change -(S:ℝ)*log (1-t) ∈ _
  constructor
  · rw [neg_mul, ← mul_neg]
    exact h.1.trans (mul_le_mul_of_nonneg_left hl spos.le)
  · linarith [h.2]

lemma level_bounds (n u : ℕ) (hu : u ≤ S) (h : S ≤ u * 2^n) :
    2*(u * 2^(level n u)) ≥ S ∧ u * 2^(level n u) ≤ S := by
  induction n generalizing u with
  | zero =>
    simp only [level, pow_zero, mul_one] at h ⊢
    omega
  | succ n ih =>
    rw [level]
    split
    next h' =>
      rw [pow_succ', ← mul_assoc u 2, mul_comm u 2]
      apply ih _ h'.le
      rw [pow_succ', ← mul_assoc u 2, mul_comm u 2] at h
      exact h
    next h' =>
      rw [pow_zero, mul_one]
      exact ⟨le_of_not_gt h', hu⟩

lemma log_two :
    (S:ℝ)*log 2 ∈ Icc (loss (S/2) : ℝ) ((loss (S/2):ℝ)+289) := by
  have h := loss_bounds (x := S/2) (by decide)
  have he : 1-((S/2:ℕ):ℝ)/S = (2:ℝ)⁻¹ := by norm_num [S]
  rwa [he, Real.log_inv, neg_mul_neg] at h

lemma log_bounds {u : ℕ} (hu : u ≤ S) (h : S ≤ u * 2^17) :
    -(S:ℝ)*log ((u:ℝ)/S) ∈ Icc (logLow u : ℝ) (logHigh u : ℝ) := by
  let k := level 17 u
  have hb : 2*(u*2^k) ≥ S ∧ u*2^k ≤ S := level_bounds _ _ hu h
  have hx := loss_bounds (x := S-u*2^k) (by omega)
  have hp : (u:ℝ) ≠ 0 := by
    have : 0 < u := Nat.pos_of_ne_zero (fun e => by rw [e] at h; norm_num [S] at h)
    positivity
  have he : 1-((S-u*2^k:ℕ):ℝ)/S = (u:ℝ)/S * 2^k := by
    rw [Nat.cast_sub hb.2, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have := spos
    field_simp
    ring
  rw [he, Real.log_mul (div_ne_zero hp spos.ne') (by positivity), Real.log_pow] at hx
  unfold logHigh logLow
  change _ ∈ Icc (((k * loss (S/2) + loss (S-u*2^k)):ℕ):ℝ)
    ((((k * loss (S/2) + loss (S-u*2^k)) + 289*(k+1)):ℕ):ℝ)
  push_cast
  constructor
  · linarith [hx.1, mul_le_mul_of_nonneg_left log_two.1 (Nat.cast_nonneg (α := ℝ) k)]
  · linarith [hx.2, mul_le_mul_of_nonneg_left log_two.2 (Nat.cast_nonneg (α := ℝ) k)]

end Sharp.FO.Quad
