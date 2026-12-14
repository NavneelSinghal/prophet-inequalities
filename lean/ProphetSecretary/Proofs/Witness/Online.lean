module

public import ProphetSecretary.Proofs.Witness.Law
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
open Sharp.IID.Finite

namespace Sharp.PS.Witness

/-- Six times the prefix sum of the prizes. Multiplying by six lets the
checker use integer coefficients without division. -/
def prefix6 (r : ℕ) : ℕ :=
  r * (7341599987650000000 + r * (577200000000000 + r * 49400000000))

def low : ℕ → ℕ
  | 0 => 0
  | r+1 => y r

def denom : ℤ := 600000000000000
def slope (r : ℕ) : ℤ := denom - 2442 * (1000 - (r:ℤ))
def intercept (r : ℕ) : ℤ :=
  denom * 10000000000 + 407 * ((prefix6 m:ℤ) - prefix6 r)

noncomputable section

theorem prefix_sum (r : ℕ) :
    (prefix6 r:ℝ) = 6 * ∑ j ∈ Finset.range r, (y j:ℝ) := by
  induction r with
  | zero => simp [prefix6]
  | succ r ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih]
    unfold prefix6 y
    push_cast
    ring

/-- Appendix E's upper bound for the value of one more IID offer.
We write the expected gains as max y x - x. -/
def T (x : ℝ) :=
  x + 10000000000 + a * ∑ j ∈ Finset.range m, (max (y j:ℝ) x - x)

theorem T_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ T x :=
  add_nonneg (by positivity) (mul_nonneg ha
    (Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (le_max_right _ _)))

theorem T_mono : Monotone T := by
  have he (x : ℝ) : T x = (1 - (m:ℝ)*a)*x + 10000000000 +
      a * ∑ j ∈ Finset.range m, max (y j:ℝ) x := by
    rw [T, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_range]
    ring
  intro x z hx
  rw [he, he]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx
    (by norm_num [m,a,D])) le_rfl) (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun _ _ => max_le_max le_rfl hx) ha)

theorem step_bound {x : ℝ} (hx : 0 ≤ x) : step μ x ≤ T x := by
  rw [step, expectation, max_eq_right hx, T, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, Finset.card_range, ← Finset.mul_sum]
  have hmax : max (H:ℝ) x ≤ (H:ℝ) + x :=
    max_le (by linarith) (by linarith [Nat.cast_nonneg (α:=ℝ) H])
  have hj : p*H = 10000000000 := by norm_num [p,H,S]
  unfold z
  linarith [mul_le_mul_of_nonneg_left hmax hp]

/-- At the (certified) moving cutoff r, T is exactly affine. -/
theorem affine_T (r : ℕ) (hr : r ≤ m) {x : ℝ} (hl : (low r:ℝ) ≤ x)
    (hu : x ≤ (y r:ℝ)) :
    (denom:ℝ) * T x = (slope r:ℝ) * x + intercept r := by
  have h1 (j : ℕ) (hj : j < r) : (y j:ℝ) ≤ x := by
    refine le_trans (Nat.cast_le.mpr ?_) hl
    cases r with
    | zero => omega
    | succ k => exact y_mono.monotone (by omega)
  have he : (∑ j ∈ Finset.range m, (max (y j:ℝ) x - x)) =
      (∑ j ∈ Finset.range m, (y j:ℝ)) - (∑ j ∈ Finset.range r, (y j:ℝ)) -
      ((m:ℝ) - r)*x := by
    rw [← Finset.sum_range_add_sum_Ico _ hr,
      Finset.sum_eq_zero (s:=Finset.range r) (by
        intro j hj; rw [max_eq_right (h1 j (Finset.mem_range.mp hj)),sub_self]),
      zero_add, Finset.sum_congr (rfl : Finset.Ico r m = _)
        (g:=fun j => (y j:ℝ) - x) (by
          intro j hj
          rw [max_eq_left (hu.trans (Nat.cast_le.mpr
            (y_mono.monotone (Finset.mem_Ico.mp hj).1)))]),
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hr,
      Finset.sum_Ico_eq_sub _ hr]
  rw [T, he]
  unfold intercept slope
  push_cast
  rw [prefix_sum, prefix_sum]
  unfold m a D denom
  push_cast
  ring

/-- Both upward roundings in witness.cpp are retained here. The real
argument of ceil is always nonnegative when used in these recurrences. -/
def draw (x : ℝ) : ℝ := ⌈T x⌉₊

def v : ℕ → ℝ
  | 0 => 0
  | k+1 => draw (v k)

def u : ℕ → ℝ
  | 0 => d
  | k+1 => ⌈(((k:ℝ)+1) * draw (u k) + max (d:ℝ) (v (k+1))) / ((k:ℝ)+2)⌉₊

theorem online_le (k : ℕ) : V μ k ≤ v k ∧ U μ d k ≤ u k := by
  have h (x z : ℝ) (hx : 0 ≤ x) (hz : x ≤ z) : step μ x ≤ draw z :=
    (step_bound hx).trans ((T_mono hz).trans (Nat.le_ceil _))
  have hv (i : ℕ) : 0 ≤ V μ i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact step_nonneg _ ih
  induction k with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    have hv' : V μ (k+1) ≤ v (k+1) := h _ _ (hv k) ih.1
    refine ⟨hv', ?_⟩
    rw [U, u]
    exact le_trans (div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left (h _ _ (U_nonneg k hd μ) ih.2) (by positivity))
      (max_le_max le_rfl hv')) (by positivity)) (Nat.le_ceil _)

theorem denom_pos : 0 < (denom:ℝ) := by norm_num [denom]

/-- The extra grid unit allows for rounding the result of T up. -/
theorem draw_bound {x z : ℝ} (hx : 0 ≤ x) (hxz : x ≤ z) {r : ℕ} (hr : r ≤ m)
    (hl : (low r:ℝ) ≤ z) (hu : z ≤ y r) :
    (denom:ℝ)*draw x ≤ (slope r:ℝ)*z + intercept r + denom := by
  rw [← affine_T r hr hl hu]
  have hh : draw x ≤ T z + 1 := (Nat.ceil_lt_add_one (T_nonneg hx)).le.trans
    (add_le_add (T_mono hxz) le_rfl)
  linarith [mul_le_mul_of_nonneg_left hh denom_pos.le]


theorem scaled_draw {x z c : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hxz : x*c ≤ z)
    {r : ℕ} (hr : r ≤ m) (hl : (low r:ℝ)*c ≤ z) (hu : z ≤ (y r:ℝ)*c) :
    (denom:ℝ)*(draw x*c) ≤ (slope r:ℝ)*z + ((intercept r:ℝ)+denom)*c := by
  have hh := draw_bound hx ((le_div_iff₀ hc).mpr hxz) hr
    ((le_div_iff₀ hc).mpr hl) ((div_le_iff₀ hc).mpr hu)
  rw [← mul_div_assoc, ← sub_le_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ hc] at hh
  linarith

/-- Store the pending value multiplied by k+1, the averaging
denominator. S is a second, purely internal scale for cubic coefficients. -/
def Holds (k : ℕ) (V W : ℝ) :=
  v k * S ≤ V ∧ u k * (((k:ℝ)+1)*S) ≤ W

theorem advance {k : ℕ} {V W V' W' : ℝ} {r q : ℕ}
    (h : Holds k V W) (hr : r ≤ m) (hq : q ≤ m)
    (vl : (low r:ℝ)*S ≤ V) (vu : V ≤ (y r:ℝ)*S)
    (wl : (low q:ℝ)*(((k:ℝ)+1)*S) ≤ W) (wu : W ≤ (y q:ℝ)*(((k:ℝ)+1)*S))
    (dv : (slope r:ℝ)*V + ((intercept r:ℝ)+denom)*S ≤ (denom:ℝ)*V')
    (dw : (slope q:ℝ)*W + ((intercept q:ℝ)+denom)*(((k:ℝ)+1)*S) +
      (denom:ℝ)*(((k:ℝ)+2)*S) + (denom:ℝ)*((d:ℝ)*S) ≤ (denom:ℝ)*W')
    (dw' : (slope q:ℝ)*W + ((intercept q:ℝ)+denom)*(((k:ℝ)+1)*S) +
      (denom:ℝ)*(((k:ℝ)+2)*S) + (denom:ℝ)*V' ≤ (denom:ℝ)*W') :
    Holds (k+1) V' W' := by
  have sp : 0 < (S:ℝ) := by norm_num [S]
  have hv : 0 ≤ v k := by cases k <;> simp [v,draw]
  have hu : 0 ≤ u k := (U_nonneg k hd μ).trans (online_le k).2
  have hv' : v (k+1) * S ≤ V' :=
    le_of_mul_le_mul_left ((scaled_draw sp hv h.1 hr vl vu).trans dv) denom_pos
  refine ⟨hv', ?_⟩
  have hh := scaled_draw (by positivity) hu h.2 hq wl wu
  have hmax : max (d:ℝ) (v (k+1)) * S ≤ max ((d:ℝ)*S) V' := by
    rw [max_mul_of_nonneg _ _ sp.le]
    exact max_le_max le_rfl hv'
  have hm := mul_le_mul_of_nonneg_left hmax denom_pos.le
  let t := ((k:ℝ)+1) * draw (u k) + max (d:ℝ) (v (k+1))
  have ht : 0 ≤ t := add_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
    (le_max_of_le_left hd)
  have hc : u (k+1) ≤ t/((k:ℝ)+2) + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg ht (by positivity))).le
  rw [Nat.cast_succ, add_assoc, one_add_one_eq_two]
  refine le_trans (mul_le_mul_of_nonneg_right hc (by positivity)) ?_
  apply le_of_mul_le_mul_left _ denom_pos
  rw [add_mul, one_mul, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  unfold t
  rcases le_total ((d:ℝ)*S) V' with h | h
  · rw [max_eq_right h] at hm
    linarith only [hm,hh,dw']
  · rw [max_eq_left h] at hm
    linarith only [hm,hh,dw]

end
end Sharp.PS.Witness
