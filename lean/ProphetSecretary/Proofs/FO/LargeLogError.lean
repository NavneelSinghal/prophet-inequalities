module

public import ProphetSecretary.Proofs.FO.LargeLogDefs
public import ProphetSecretary.Proofs.FO.RootLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Real Set

namespace Sharp.FO.Large

/-- free-order.tex:2211–2223. At argument t, the scaled power after
k-1 rounded multiplications is at most k units too small. -/
theorem terms_error {x : ℕ} {t : ℝ} (ht : t = (x:ℝ)/scale) (hx : t ∈ Icc (0:ℝ) 1)
    (n k v : ℕ) (hk : 0 < k) (hv : (scale:ℝ)*t^k ∈ Icc (v:ℝ) (v+k:ℝ)) :
    ((scale:ℝ) * ∑ i ∈ Finset.range n, t^(i+k) / ((i:ℝ)+k)) ∈
      Icc (Quad.terms x n k v : ℝ) ((Quad.terms x n k v:ℝ)+2*n) := by
  induction n generalizing k v with
  | zero => simp [Quad.terms]
  | succ n ih =>
    have hv' : (scale:ℝ)*t^(k+1) ∈ Icc ((v*x/scale:ℕ):ℝ) (((v*x/scale:ℕ):ℝ)+(k+1:ℕ)) := by
      have h := Quad.floor_bounds (v*x) (b:=scale) (by decide)
      rw [Nat.cast_mul, mul_div_assoc, ← ht] at h
      rw [pow_succ, ← mul_assoc, Nat.cast_add, Nat.cast_one]
      have hkt := mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg (α:=ℝ) k)
      exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hv.1 hx.1),
        (mul_le_mul_of_nonneg_right hv.2 hx.1).trans (by linarith [h.2])⟩
    have H := ih (k+1) (v*x/scale) (Nat.succ_pos k) hv'
    have h := Quad.floor_bounds v hk
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    have h₀ : (scale:ℝ)*(t^k / k) ∈ Icc ((v/k:ℕ):ℝ) (((v/k:ℕ):ℝ)+2) := by
      rw [← mul_div_assoc]
      exact ⟨h.1.trans (div_le_div_of_nonneg_right hv.1 hk'.le),
        (div_le_div_of_nonneg_right hv.2 hk'.le).trans (by
          rw [add_div, div_self hk'.ne']; linarith [h.2])⟩
    rw [Quad.terms, Finset.sum_range_succ', mul_add]
    change _ ∈ Icc (((v/k + Quad.terms x n (k+1) (v*x/scale):ℕ)):ℝ)
      ((((v/k + Quad.terms x n (k+1) (v*x/scale):ℕ)):ℝ)+2*(↑(n+1:ℕ):ℝ))
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add,
      show ∀ i, i+1+k = i+(k+1) by omega] at H ⊢
    simp only [add_assoc, add_comm (1:ℝ) (k:ℝ)] at H ⊢
    constructor <;> linarith [h₀.1, h₀.2, H.1, H.2]

theorem series_error {x n : ℕ} {t b : ℝ} (ht : t = (x:ℝ)/scale) (hx : t ≤ b)
    (hb : b < 1) (hr : b^(n+1)/(1-b) ≤ 1/(scale:ℝ)) :
    -(scale:ℝ)*log (1-t) ∈ Icc (Quad.terms x n 1 x:ℝ)
      ((Quad.terms x n 1 x:ℝ)+2*n+1) := by
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have sp : 0 < (scale:ℝ) := Quad.spos
  have hlt : |t| < 1 := by rw [abs_of_nonneg ht0]; exact hx.trans_lt hb
  have hi : (scale:ℝ)*t^1 ∈ Icc (x:ℝ) ((x:ℝ)+(1:ℕ)) := by
    rw [pow_one, ht, mul_div_cancel₀ _ sp.ne']
    simp
  have h := terms_error ht ⟨ht0,(hx.trans_lt hb).le⟩ n 1 x (by decide) hi
  simp only [Nat.cast_one] at h
  have hl := sum_le_hasSum (Finset.range n)
    (fun i _ => div_nonneg (pow_nonneg ht0 _) (by positivity))
    (Real.hasSum_pow_div_log_of_abs_lt_one hlt)
  have he := Real.abs_log_sub_add_sum_range_le hlt n
  rw [abs_of_nonneg ht0] at he
  have he' : t^(n+1)/(1-t) ≤ 1/(scale:ℝ) := by
    exact (div_le_div₀ (by have := ht0.trans hx; positivity)
      (pow_le_pow_left₀ ht0 hx _) (by linarith) (sub_le_sub_left hx _)).trans hr
  have hu := mul_le_mul_of_nonneg_left (abs_le.mp (he.trans he')).1 sp.le
  rw [mul_neg, mul_one_div, div_self sp.ne'] at hu
  constructor
  · rw [neg_mul, ← mul_neg]
    exact h.1.trans (mul_le_mul_of_nonneg_left hl sp.le)
  · linarith [h.2]

theorem table_tail : (0.94:ℝ)^(1200+1)/(1-0.94) ≤ 1/(scale:ℝ) := by
  rw [show (0.94:ℝ) = 47/50 by norm_num, div_pow]
  field_simp
  norm_num [scale]
  rw [le_div_iff₀ (by norm_num)]
  exact_mod_cast (by decide +kernel : (47:ℕ)^1201 * 50 * 100000000000000000000000000 ≤ 50^1201 * 3)

theorem small_tail : ((1:ℝ)/60)^(15+1)/(1-1/60) ≤ 1/(scale:ℝ) := by
  norm_num [scale]

/-- Moving a real input up by at most one unit costs at most c units
when 1/(1-u) ≤ c. -/
theorem round_error {v u c : ℝ} (hu : u < 1) (hv : v ≤ u)
    (h : (scale:ℝ)*(u-v) ≤ 1) (hc : 1 ≤ c*(1-u)) :
    -(scale:ℝ)*log (1-u) ∈ Icc (-(scale:ℝ)*log (1-v)) (-(scale:ℝ)*log (1-v)+c) := by
  have sp : 0 < (scale:ℝ) := Quad.spos
  have h1 : 0 < 1-u := by linarith
  have h2 : 0 < 1-v := by linarith
  have hm := Real.log_le_log h1 (sub_le_sub_left hv 1)
  have hb := Real.log_le_sub_one_of_pos (div_pos h2 h1)
  rw [Real.log_div h2.ne' h1.ne'] at hb
  have h3 : (scale:ℝ)*((1-v)/(1-u)-1) ≤ c := by
    rw [mul_sub, ← mul_div_assoc, sub_le_iff_le_add, div_le_iff₀ h1]
    linarith
  constructor
  · exact mul_le_mul_of_nonpos_left hm (neg_nonpos.mpr sp.le)
  · linarith [mul_le_mul_of_nonneg_left hb sp.le]

end Sharp.FO.Large
