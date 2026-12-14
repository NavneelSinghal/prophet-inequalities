module

public import ProphetSecretary.Proofs.Windows.StripKernelCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite geometric estimates at a strip anchor. The right anchor
may have ratio up to 4/5. Six copies of the final weighted term suffice
for every order at least 19, in particular the strip order 24. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Sharp.Windows.StripDP.Kernel
open Single

namespace Anchor

def weight (n i : ℕ) : ℝ := ((i:ℝ)+1) * (if i = n then 6 else 1)

theorem weight_nn (n i : ℕ) : 0 ≤ weight n i := by
  unfold weight
  split <;> positivity

def series (n : ℕ) (w : ℕ → ℝ) (x : ℝ) :=
  ∑ i ∈ Finset.range (n+1), w i * x^i

private theorem geom (n : ℕ) (x : ℝ) :
    (∑ i ∈ Finset.range n, x^i) * (1-x) = 1-x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,add_mul,ih,pow_succ]
    ring

private theorem geom2 (n : ℕ) (x : ℝ) :
    (∑ i ∈ Finset.range n, ((i:ℝ)+1) * x^i) * (1-x)^2 =
      1 - (((n:ℝ)+1)*(1-x)+x)*x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,add_mul,ih,pow_succ,Nat.cast_succ]
    ring

variable {x : ℝ}

theorem theta_le (n : ℕ) (hx : x ∈ Icc (0:ℝ) (4/5)) :
    series n (fun _ => 1) x ≤ 1/(1-x) := by
  rw [le_div_iff₀ (by linarith only [hx.2] : 0 < 1-x)]
  simp only [series,one_mul,geom]
  exact sub_le_self _ (pow_nonneg hx.1 _)

theorem mass_le (n : ℕ) (hx : x ∈ Icc (0:ℝ) (4/5)) :
    series n (fun i => (i:ℝ)+1) x ≤ 1/(1-x)^2 := by
  have hp : 0 < 1-x := by linarith only [hx.2]
  rw [le_div_iff₀ (pow_pos hp 2),series,geom2]
  exact sub_le_self _ (mul_nonneg (add_nonneg
    (mul_nonneg (by positivity) hp.le) hx.1) (pow_nonneg hx.1 _))

theorem moment_ge {n : ℕ} (hn : 19 ≤ n) (hx : x ∈ Icc (0:ℝ) (4/5)) :
    1/(1-x)^2 ≤ series n (weight n) x := by
  have hp : 0 < 1-x := by linarith only [hx.2]
  have h₀ : (20:ℝ) ≤ n+1 := by exact_mod_cast Nat.succ_le_succ hn
  have hlo : (1:ℝ)/5 ≤ 1-x := by linarith only [hx.2]
  have hmid : (1:ℝ)/5 ≤ 6*(1-x)-1 := by linarith only [hx.2]
  have hm := mul_le_mul (mul_le_mul h₀ hlo (by norm_num) (by positivity)) hmid
    (by norm_num) (by positivity)
  have he : (((n:ℝ)+1)*(1-x)+x) ≤ ((n:ℝ)+1)*6*(1-x)^2 := by
    linarith only [hm,hx.2]
  have hsum : (∑ i ∈ Finset.range n, weight n i * x^i) =
      ∑ i ∈ Finset.range n, ((i:ℝ)+1) * x^i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [weight,ite_eq_right (Finset.mem_range.mp hi).ne,mul_one]
  rw [div_le_iff₀ (pow_pos hp 2),series,Finset.sum_range_succ,hsum,add_mul,geom2,
    weight,ite_eq_left rfl]
  linarith only [mul_le_mul_of_nonneg_right he (pow_nonneg hx.1 n)]

end Anchor

def polyT (n : ℕ) (T : ℕ → ℝ) (b : ℝ) :=
  ∑ i ∈ Finset.range (n+1), T i * b^i
def polyA (n : ℕ) (T : ℕ → ℝ) (b : ℝ) :=
  ∑ i ∈ Finset.range (n+1), ((i:ℝ)+1) * T i * b^i
def polyC (n : ℕ) (Q : ℕ → ℝ) (b : ℝ) :=
  ∑ i ∈ Finset.range (n+1), Anchor.weight n i * Q i * b^i

end Sharp.Windows.StripDP.Kernel
