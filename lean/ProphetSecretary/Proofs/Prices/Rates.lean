module

public import ProphetSecretary.Proofs.Prices.Arithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
open Real Set
namespace Sharp.Prices.Cert

/-! The two logarithm series in ran-num.tex. After n terms the upper
bound includes the geometric tail with denominator n+1. -/

def lowerTerms (x : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, k, p => p/k + lowerTerms x n (k+1) (dn p x)

def upperTerms (x : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, k, p => hi p (k*(S-x))
  | n+1, k, p => ce p k + upperTerms x n (k+1) (up p x)

def logLower (x : ℕ) := lowerTerms x 12 1 x
def logUpper (x : ℕ) := upperTerms x 18 1 x

variable {x k p : ℕ} {t : ℝ}

theorem shift (h : HasSum (fun i : ℕ => val x^(i+k)/((i:ℝ)+k)) t) :
    HasSum (fun i : ℕ => val x^(i+(k+1))/((i:ℝ)+(k+1:ℕ))) (t-val x^k/k) := by
  have hh := (hasSum_nat_add_iff' 1).mpr h
  simp only [Finset.sum_range_one,Nat.cast_zero,zero_add,Nat.cast_add,Nat.cast_one,
    add_assoc,add_comm 1 k,add_comm (1:ℝ) (k:ℝ)] at hh ⊢
  exact hh

theorem lowerTerms_le (n : ℕ) (hp : val p ≤ val x^k)
    (h : HasSum (fun i : ℕ => val x^(i+k)/((i:ℝ)+k)) t) :
    val (lowerTerms x n k p) ≤ t := by
  have hx := nn x
  induction n generalizing k p t with
  | zero =>
    rw [lowerTerms,val_zero]
    rw [← h.tsum_eq]
    exact tsum_nonneg fun _ => by positivity
  | succ n ih =>
    rw [lowerTerms,val_add]
    have hp' : val (dn p x) ≤ val x^(k+1) := by
      rw [pow_succ]
      exact (dn_le p x).trans (mul_le_mul_of_nonneg_right hp hx)
    linarith only [ih hp' (shift h),
      (floor_le p k).trans (div_le_div_of_nonneg_right hp (Nat.cast_nonneg k))]

theorem le_upperTerms (n : ℕ) (hx : val x < 1) (hk : 0 < k) (hp : val x^k ≤ val p)
    (h : HasSum (fun i : ℕ => val x^(i+k)/((i:ℝ)+k)) t) :
    t ≤ val (upperTerms x n k p) := by
  have hx₀ := nn x
  induction n generalizing k p t with
  | zero =>
    rw [upperTerms]
    have hg := ((hasSum_geometric_of_lt_one hx₀ hx).mul_right (val p)).div_const (k:ℝ)
    have ht : t ≤ (1-val x)⁻¹*val p/k := by
      apply hasSum_le _ h hg
      intro i
      rw [pow_add]
      exact div_le_div₀ (mul_nonneg (pow_nonneg hx₀ _) (nn _))
        (mul_le_mul_of_nonneg_left hp (pow_nonneg hx₀ _)) (by positivity)
        (le_add_of_nonneg_left (Nat.cast_nonneg _))
    refine ht.trans (le_trans ?_ (le_hi _ _))
    have hx' := val_le.mp (hx.le.trans val_one.ge)
    rw [val_mul',val_sub hx',val_one,← div_div]
    exact le_of_eq (by ring)
  | succ n ih =>
    rw [upperTerms,val_add]
    have hp' : val x^(k+1) ≤ val (up p x) := by
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right hp hx₀).trans (le_up p x)
    linarith only [ih (Nat.succ_pos k) hp' (shift h),
      (div_le_div_of_nonneg_right hp (Nat.cast_nonneg k)).trans (le_ce p k)]

theorem log_enclosure (hx : val x < 1) :
    -log (1-val x) ∈ Icc (val (logLower x)) (val (logUpper x)) := by
  have h : HasSum (fun i : ℕ => val x^(i+1)/((i:ℝ)+(1:ℕ))) (-log (1-val x)) := by
    simpa using Real.hasSum_pow_div_log_of_abs_lt_one (x := val x)
      (by rw [abs_of_nonneg (nn x)]; exact hx)
  exact ⟨lowerTerms_le 12 (by simp) h,le_upperTerms 18 hx (by decide) (by simp) h⟩

theorem log_lower {w : ℝ} (hx : val x ≤ w) (hw : w < 1) :
    val (logLower x) ≤ -log (1-w) := by
  have hl := Real.log_le_log (sub_pos.mpr hw) (sub_le_sub_left hx 1)
  exact (log_enclosure (hx.trans_lt hw)).1.trans (neg_le_neg hl)

theorem log_upper {w : ℝ} (hx : w ≤ val x) (hw : val x < 1) :
    -log (1-w) ≤ val (logUpper x) := by
  have hl := Real.log_le_log (sub_pos.mpr hw) (sub_le_sub_left hx 1)
  exact (neg_le_neg hl).trans (log_enclosure hw).2

theorem log_remainder_lower {w : ℝ} (hx : val x ≤ w) (hw : w < 1) :
    val (logLower x)-val x ≤ -log (1-w)-w := by
  have h₀ := (log_enclosure (hx.trans_lt hw)).1
  have hx₁ := sub_pos.mpr (hx.trans_lt hw)
  have hw₁ := sub_pos.mpr hw
  have hy : 0 ≤ w-val x := sub_nonneg.mpr hx
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hw₁ hx₁)
  rw [Real.log_div hw₁.ne' hx₁.ne'] at h₁
  have h₂ : (1-w)/(1-val x) ≤ 1-(w-val x) := by
    rw [div_le_iff₀ hx₁]
    linarith only [mul_nonneg hy (nn x)]
  linarith only [h₀,h₁,h₂]

end Sharp.Prices.Cert
