module

public import ProphetSecretary.Proofs.Fixed.DirectCheckRule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.DirectCheck
open Loss Rank
variable {n : ℕ} {f : Fn} {l : ℝ}

def node (l : ℝ) (n i : ℕ) := (i:ℝ)*(l/n)
def mid (n i : ℕ) := (node 1 n i + node 1 n (i+1))/2
def mean (n : ℕ) (g : ℕ → ℝ) := (∑ i ∈ Finset.range n, g i) / n
def trap (n : ℕ) (g : ℕ → ℝ) := mean n (fun i => (g i + g (i+1))/2)

theorem node_end (l : ℝ) (hn : 0 < n) : node l n n = l :=
  mul_div_cancel₀ _ (by positivity)

theorem node_width (l : ℝ) (n i : ℕ) : node l n (i+1) - node l n i = l/n := by
  simp only [node,Nat.cast_add,Nat.cast_one]
  ring

theorem node_mono (hl : 0 ≤ l) (n : ℕ) : Monotone (node l n) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem node_mem (hl : 0 ≤ l) (hn : 0 < n) {i : ℕ} (hi : i ≤ n) :
    node l n i ∈ Icc 0 l :=
  ⟨by unfold node; positivity,(node_mono hl n hi).trans_eq (node_end l hn)⟩

theorem cell_int (hl : 0 ≤ l) (hn : 0 < n) (hf : IntervalIntegrable f volume 0 l)
    {i : ℕ} (hi : i < n) : IntervalIntegrable f volume (node l n i) (node l n (i+1)) := by
  refine hf.mono_set (uIcc_subset_uIcc ?_ ?_) <;> rw [uIcc_of_le hl]
  · exact node_mem hl hn hi.le
  · exact node_mem hl hn hi

theorem sum_rule (hl : 0 ≤ l) (hn : 0 < n) (hf : IntervalIntegrable f volume 0 l)
    (g : ℕ → ℝ) (e : ℝ)
    (hh : ∀ i < n, (l/n)*(g i - e) ≤ ∫ t in node l n i..node l n (i+1), f t) :
    l*(mean n g - e) ≤ ∫ t in (0:ℝ)..l, f t := by
  have he := Finset.sum_le_sum (s:=Finset.range n) fun i hi => hh i (Finset.mem_range.mp hi)
  rw [intervalIntegral.sum_integral_adjacent_intervals (a:=node l n)
      (fun _ hi => cell_int hl hn hf hi),node_end l hn,
    show node l n 0 = 0 by simp [node],← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul] at he
  refine le_trans (le_of_eq ?_) he
  unfold mean
  field_simp

theorem midpoint_rule (hn : 0 < n) (hf : IntervalIntegrable f volume 0 1)
    (hc : ConvexOn ℝ unit (fun s => f s + 6*s^2/2)) :
    mean n (fun i => f (mid n i)) - 6/(24*(n:ℝ)^2) ≤ ∫ t in (0:ℝ)..1, f t := by
  rw [← one_mul (mean _ _ - _)]
  refine sum_rule zero_le_one hn hf _ _ fun i hi => ?_
  have h := midpoint_estimate hc (cell_int zero_le_one hn hf hi)
    (node_mono zero_le_one n (Nat.le_succ i))
    (Icc_subset_Icc (node_mem zero_le_one hn hi.le).1 (node_mem zero_le_one hn hi).2)
  rw [node_width] at h
  rw [show (6:ℝ)*(1/n)^2/24 = 6/(24*(n:ℝ)^2) by field_simp] at h
  exact h

theorem trapezoid_rule (hl : 0 ≤ l) (hn : 0 < n) (hf : IntervalIntegrable f volume 0 l)
    (hc : Upper (1/12) (Icc 0 l) f) (g : ℕ → ℝ) (e : ℝ)
    (hg : ∀ i ≤ n, g i - e ≤ f (node l n i)) :
    l * (trap n g - e - l^2/(144*(n:ℝ)^2)) ≤ ∫ t in (0:ℝ)..l, f t := by
  rw [sub_sub,trap]
  refine sum_rule hl hn hf _ _ fun i hi => ?_
  have h := trapezoid_estimate hc (cell_int hl hn hf hi)
    (node_mono hl n (Nat.le_succ i)) (node_mem hl hn hi.le) (node_mem hl hn hi)
  rw [node_width,show (1:ℝ)/12*(l/n)^2/12 = l^2/(144*(n:ℝ)^2) by field_simp; ring] at h
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [hg i hi.le,hg (i+1) hi])
    (div_nonneg hl (Nat.cast_nonneg _))) h

end Sharp.Fixed.DirectCheck
