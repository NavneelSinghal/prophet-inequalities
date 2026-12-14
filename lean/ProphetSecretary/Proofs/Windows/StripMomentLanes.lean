module

public import ProphetSecretary.Proofs.Windows.StripMomentTruncate
public import ProphetSecretary.Proofs.Common.PackedPolynomial
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-! Masking and extracting the three blocks of moment coefficients.
Each block has seven payload positions and space for one more coefficient
from a multiplication by a linear polynomial. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.PackedMoment.Lanes
open Polynomial Finset PackedOrder PackedPolynomial Truncate
set_option exponentiation.threshold 8192

def R : ℕ := 2^320
def join (x y z : ℕ) := x + R^8 * (y + R^8*z)
def mask := join (R^7-1) (R^7-1) (R^7-1)

private theorem mask_pair {x : ℕ} (y m : ℕ) (hx : x < R^8) :
    (x + R^8*y) &&& ((R^7-1) + R^8*m) = x % R^7 + R^8 * (y &&& m) := by
  have hp : (0:ℕ) < R^8 := by decide
  have ht : R^7-1 < R^8 := by decide
  have he (a b : ℕ) : (a &&& b) = (a % R^8 &&& b % R^8) + R^8 * (a / R^8 &&& b / R^8) := by
    change a &&& b = (a % 2^2560 &&& b % 2^2560) + 2^2560 * (a / 2^2560 &&& b / 2^2560)
    rw [← Nat.and_mod_two_pow,← Nat.and_div_two_pow,Nat.mod_add_div]
  rw [he,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt ht,Nat.add_mul_div_left _ _ hp,Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt hx,Nat.div_eq_of_lt ht,zero_add,zero_add]
  exact congrArg (· + R^8*(y &&& m)) (Nat.and_two_pow_sub_one_eq_mod x 2240)

theorem mask_join {x y z : ℕ} (hx : x < R^8) (hy : y < R^8) :
    join x y z &&& mask = join (x % R^7) (y % R^7) (z % R^7) := by
  have h : z &&& (R^7-1) = z % R^7 := Nat.and_two_pow_sub_one_eq_mod z 2240
  rw [mask,join,join,mask_pair _ _ hx,mask_pair _ _ hy,h,join]

theorem cut_degree (f : ℕ[X]) : (cut f).natDegree ≤ 6 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [cut,finsetSum_coeff]
  refine sum_eq_zero fun j hj => ?_
  have := mem_range.mp hj
  rw [coeff_C_mul_X_pow,ite_eq_right (by omega : i ≠ j)]

theorem eval_lt {f : ℕ[X]} {n : ℕ} (hd : f.natDegree ≤ n) (hb : f.eval 1 < R) :
    f.eval R < R^(n+1) := by
  calc
    _ ≤ f.eval 1 * R^n := by
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd), eval_eq_sum_range' (Nat.lt_succ_of_le hd),
        Finset.sum_mul]
      apply sum_le_sum
      intro i hi
      rw [one_pow,mul_one]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < R)
        (Nat.le_of_lt_succ (mem_range.mp hi)))
    _ < _ := by
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_right hb (pow_pos (by decide : 0 < R) _)

theorem mod_cut {f : ℕ[X]} (hd : f.natDegree ≤ 7) (hb : f.eval 1 < R) :
    f.eval R % R^7 = (cut f).eval R := by
  have hl := eval_lt (cut_degree f) ((le_of_add_le_left (mass f).le).trans_lt hb)
  have he : f.eval R = (cut f).eval R + f.coeff 7 * R^7 := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd),sum_range_succ,cut,eval_finsetSum]
    simp
  rw [he,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hl]

theorem mod_mass {f : ℕ[X]} (hb : f.eval 1 < R-1) : f.eval R % (R-1) = f.eval 1 := by
  have hr : R ≡ 1 [MOD R-1] := by decide
  have hm (n : ℕ) : (∑ i ∈ range n, f.coeff i * R^i) ≡
      (∑ i ∈ range n, f.coeff i * 1^i) [MOD R-1] := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [sum_range_succ,sum_range_succ]
      exact ih.add ((hr.pow n).mul_left _)
  have he : f.eval R ≡ f.eval 1 [MOD R-1] := by
    rw [eval_eq_sum_range,eval_eq_sum_range]
    exact hm _
  exact Eq.trans he (Nat.mod_eq_of_lt hb)

private theorem pack_read {n i : ℕ} {a : ℕ → ℕ} (ha : ∀ j < n, a j < R) (hi : i < n) :
    pack R n a / R^i % R = a i := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    have h := ha 0 (Nat.zero_lt_succ _)
    cases i with
    | zero => rw [pack,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
    | succ i =>
      rw [pack,pow_succ',← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide : 0 < R),Nat.div_eq_of_lt h,zero_add]
      exact ih (a := fun j => a (j+1)) (fun j hj => ha _ (Nat.succ_lt_succ hj))
        (Nat.lt_of_succ_lt_succ hi)

private theorem read_eval {f : ℕ[X]} (hd : f.natDegree ≤ 6) (hb : f.eval 1 < R)
    {i : ℕ} (hi : i ≤ 6) : f.eval R / R^i % R = f.coeff i := by
  rw [← pack_eval _ (Nat.lt_succ_of_le hd)]
  exact pack_read (fun j hj =>
    (coeff_le_one hd j (Nat.le_of_lt_succ hj)).trans_lt hb) (Nat.lt_succ_of_le hi)

theorem top_group {x y : ℕ} (z : ℕ) (hx : x < R^8) (hy : y < R^8) :
    join x y z >>> 5120 = z := by
  rw [Nat.shiftRight_eq_div_pow,show 2^5120 = R^8 * R^8 by rfl,← Nat.div_div_eq_div_mul,
    join,Nat.add_mul_div_left _ _ (by decide : 0 < R^8),Nat.div_eq_of_lt hx,zero_add,
    Nat.add_mul_div_left _ _ (by decide : 0 < R^8),Nat.div_eq_of_lt hy,zero_add]

private theorem read_low {i : ℕ} (x y : ℕ) (hi : i ≤ 6) :
    (x+R^8*y) / R^i % R = x / R^i % R := by
  have hd : R^8 = R^i * (R * R^(7-i)) := by rw [← pow_succ', ← pow_add]; congr 1; omega
  rw [hd,mul_assoc,mul_assoc,Nat.add_mul_div_left _ _ (pow_pos (by decide : 0 < R) _),
    Nat.add_mul_mod_self_left]

theorem read_groups {f g h : ℕ[X]} (hf : f.natDegree ≤ 6) (hg : g.natDegree ≤ 6)
    (hh : h.natDegree ≤ 6) (bf : f.eval 1 < R) (bg : g.eval 1 < R) (bh : h.eval 1 < R)
    {i : ℕ} (hi : i ≤ 6) :
    let data := join (f.eval R) (g.eval R) (h.eval R)
    digit data 320 i = f.coeff i ∧ digit data 320 (i+8) = g.coeff i ∧
      digit data 320 (i+16) = h.coeff i := by
  have hx : f.eval R < R^8 := (eval_lt hf bf).trans (by decide : R^7 < R^8)
  have hy : g.eval R < R^8 := (eval_lt hg bg).trans (by decide : R^7 < R^8)
  have dr (x k : ℕ) : digit x 320 k = x / R^k % R := by
    rw [digit,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul]; rfl
  dsimp only
  rw [dr,dr,dr, Nat.add_comm i 8, Nat.add_comm i 16,pow_add,pow_add,
    show R^16 = R^8 * R^8 from (pow_add R 8 8),← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
  unfold join
  rw [Nat.add_mul_div_left _ _ (by decide : 0 < R^8),Nat.div_eq_of_lt hx,zero_add,
    Nat.add_mul_div_left _ _ (by decide : 0 < R^8),Nat.div_eq_of_lt hy,zero_add,
    read_low _ _ hi,read_low _ _ hi]
  exact ⟨read_eval hf bf hi,read_eval hg bg hi,read_eval hh bh hi⟩

end Sharp.Windows.StripDP.PackedMoment.Lanes
