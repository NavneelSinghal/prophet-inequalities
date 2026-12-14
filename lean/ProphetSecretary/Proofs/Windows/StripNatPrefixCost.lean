module

public import ProphetSecretary.Proofs.Windows.StripInteger
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Charges before the distinguished run starts. Blocks are listed
backwards, just like the recurrence controls. Their costs use the
same units as the top amount and include the lift. -/

@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.NatControl
open Integer

structure PrefixLine where
  s : ℕ
  first : ℤ
  last : ℤ

/-- A one-cell block only evaluates the first endpoint. Before the
cutoff these blocks may be used for the individual negative prices. -/
def PrefixLine.twice (b : PrefixLine) : ℤ :=
  b.s * (b.first + if b.s = 1 then b.first else b.last)

def PrefixLine.upper (b : PrefixLine) (a : Test) (e : ℕ) :=
  ∀ i < b.s, a.charge true (e-b.s+i) a.n ≤
    line (i / ((b.s:ℝ)-1)) (price b.first) (price b.last)

def PrefixFees (a : Test) (k : ℕ) : List PrefixLine → Prop
  | [] => True
  | b::bs => b.upper a k ∧ PrefixFees a (k-b.s) bs

def prefixCheck (k : ℕ) (budget : ℤ) : List PrefixLine → Bool
  | [] => decide (k = 0 ∧ 0 ≤ budget)
  | b::bs => decide (b.s ≤ k) && prefixCheck (k-b.s) (budget-b.twice) bs

private theorem sum_line (s : ℕ) (x y : ℝ) :
    2 * (∑ i ∈ Finset.range s, line (i / ((s:ℝ)-1)) x y) =
      (s:ℝ)*(x + if s = 1 then x else y) := by
  by_cases h : s = 1
  · simp [h,line,two_mul]
  by_cases hz : s = 0
  · simp [hz]
  have hs : (1:ℝ) < s := by exact_mod_cast (show 1 < s by omega)
  have he : (s:ℝ)-1 ≠ 0 := (sub_pos.mpr hs).ne'
  have hu := congrArg (fun m : ℕ => (m:ℝ)) (Finset.sum_range_id_mul_two s)
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,
    Nat.cast_sub (show 1 ≤ s by omega),Nat.cast_one] at hu
  have hh : (∑ i ∈ Finset.range s, (i:ℝ)) = s*((s:ℝ)-1)/2 := by linarith
  simp only [line,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,
    ← Finset.sum_div,hh,Finset.sum_const,Finset.card_range,nsmul_eq_mul,ite_eq_right h]
  field_simp
  ring

variable {a : Test} {e : ℕ} {b : PrefixLine} {bs : List PrefixLine} {budget : ℤ}

theorem PrefixLine.bound (hu : b.upper a e) (hs : b.s ≤ e) :
    2 * accumulated a true e ≤
      2 * accumulated a true (e-b.s) + price b.twice := by
  have ht := Finset.sum_le_sum (s:=Finset.range b.s)
    (fun i hi => hu i (Finset.mem_range.mp hi))
  have h := mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)
  rw [sum_line] at h
  have hh : accumulated a true e =
      accumulated a true (e-b.s) +
      ∑ i ∈ Finset.range b.s, a.charge true (e-b.s+i) a.n := by
    unfold accumulated
    rw [← Finset.sum_range_add (fun i => a.charge true i a.n),Nat.sub_add_cancel hs]
  rw [hh,mul_add]
  apply add_le_add le_rfl
  refine h.trans_eq ?_
  unfold twice price
  split <;> push_cast <;> ring

private theorem prefix_bound (hf : PrefixFees a e bs)
    (hc : prefixCheck e budget bs = true) :
    2 * accumulated a true e ≤ price budget := by
  induction bs generalizing e budget with
  | nil =>
    obtain ⟨rfl,h⟩ := of_decide_eq_true hc
    simp only [accumulated,Finset.range_zero,Finset.sum_empty,mul_zero,price]
    positivity
  | cons b bs ih =>
    rw [prefixCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
    rw [PrefixFees] at hf
    refine (PrefixLine.bound hf.1 hc.1).trans ((add_le_add (ih hf.2 hc.2) le_rfl).trans_eq ?_)
    simp only [price,Int.cast_sub]
    ring

theorem PrefixFees.cost (hf : PrefixFees a e bs)
    (hc : prefixCheck e (2*budget) bs = true) :
    accumulated a true e ≤ price budget := by
  have h := prefix_bound hf hc
  simp only [price,Int.cast_mul,Int.cast_ofNat] at h ⊢
  linarith only [h]

end Sharp.Windows.StripDP.NatControl
