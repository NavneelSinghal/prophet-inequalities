module

public import ProphetSecretary.Proofs.FO.SmallEnvelopeCheck

/-! Verification of the increasing-slope envelope search from small.py.
Comparisons with columns outside the neighboring maximizing indices follow
from the comparison at the previous or next node. -/

@[expose] public section
noncomputable section
namespace Sharp.FO.Small.Env

lemma every_true {f : ℕ → Bool} {n : ℕ} (h : every f n = true) {i : ℕ} (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ih h.1 hi
    · exact h.2

lemma total_sum (f : ℕ → ℕ) (n : ℕ) : total f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Finset.sum_range_succ]

lemma node_mono : Monotone nodeInt :=
  fun _ _ h => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)

def line (data i j : ℕ) := ((column data j:ℝ) - nodeInt i) / j

lemma cross {data i j b : ℕ} (hj : 0 < j) (hb : 0 < b) :
    line data i j ≤ line data i b ↔
      (column data j : ℝ) * b + (nodeInt i : ℝ) * j ≤
        (column data b : ℝ) * j + (nodeInt i : ℝ) * b := by
  unfold line
  rw [div_le_div_iff₀ (by exact_mod_cast hj : (0:ℝ) < j) (by exact_mod_cast hb : (0:ℝ) < b)]
  constructor <;> intro h <;> linarith

lemma shift {data i j k b : ℕ} (hj : 0 < j) (hb : 0 < b)
    (h : line data i j ≤ line data i b)
    (hs : 0 ≤ ((nodeInt k:ℝ)-nodeInt i)*((b:ℝ)-j)) :
    line data k j ≤ line data k b := by
  rw [cross hj hb] at h ⊢
  linarith only [h,hs]

structure Verified (data best m : ℕ) : Prop where
  lastPos : 1 ≤ m
  lastLe : m ≤ last
  tail : column data m = S
  idx : ∀ i ≤ N, 1 ≤ index best i ∧ index best i ≤ m ∧
    left best i ≤ index best i ∧ index best i ≤ right best m i
  comparisons : ∀ i ≤ N, ∀ j, 1 ≤ j → left best i ≤ j → j ≤ right best m i →
    line data i j ≤ line data i (index best i)

variable {data best m a : ℕ}

lemma verified (h : check a data best m = true) :
    Verified data best m ∧ numerical a data best = true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  have hh (i : ℕ) (hi : i ≤ N) := every_true h.1.2 (Nat.lt_succ_of_le hi)
  simp only [bestAt, Bool.and_eq_true, decide_eq_true_eq] at hh
  refine ⟨⟨h.1.1.1,h.1.1.2.1,h.1.1.2.2,fun i hi => (hh i hi).1,?_⟩,h.2⟩
  intro i hi j hj hl hr
  have hb := every_true (hh i hi).2
    (show j-left best i < right best m i-left best i+1 by omega)
  simp only [better,Nat.add_sub_of_le hl,decide_eq_true_eq] at hb
  rw [cross hj (hh i hi).1.1]
  exact_mod_cast hb

namespace Verified
variable (h : Verified data best m)
include h

lemma from_left (i : ℕ) (hi : i ≤ N) (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ index best i) :
    line data i j ≤ line data i (index best i) := by
  induction i with
  | zero => exact h.comparisons 0 hi j hj (by simpa [left]) (hj'.trans (h.idx _ hi).2.2.2)
  | succ i ih =>
    rcases le_total j (index best i) with hle | hge
    · have h' := ih (Nat.le_of_succ_le hi) hle
      refine (shift hj (h.idx i (Nat.le_of_succ_le hi)).1 h' ?_).trans
        (h.comparisons _ hi _ (h.idx i (Nat.le_of_succ_le hi)).1
          (by simp [left]) (by simpa [left] using
            (h.idx _ hi).2.2.1.trans (h.idx _ hi).2.2.2))
      exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast node_mono (Nat.le_succ i)))
        (sub_nonneg.mpr (by exact_mod_cast hle))
    · exact h.comparisons _ hi j hj (by simpa [left]) (hj'.trans (h.idx _ hi).2.2.2)

lemma from_right (i : ℕ) (hi : i ≤ N) (j : ℕ) (hj : index best i ≤ j) (hj' : j ≤ m) :
    line data i j ≤ line data i (index best i) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    exact h.comparisons N le_rfl j ((h.idx _ le_rfl).1.trans hj)
      ((h.idx _ le_rfl).2.2.1.trans hj) (by simpa [right])
  | of_succ i hi ih =>
    rcases le_total (index best (i+1)) j with hge | hle
    · have h' := ih hge
      refine (shift ((h.idx _ hi).1.trans hge) (h.idx _ hi).1 h' ?_).trans
        (h.comparisons _ hi.le _ (h.idx _ hi).1
          ((h.idx i hi.le).2.2.1.trans (by simpa [right,hi.ne] using (h.idx i hi.le).2.2.2))
          (by simp [right,hi.ne]))
      exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (by exact_mod_cast node_mono (Nat.le_succ i)))
        (sub_nonpos.mpr (by exact_mod_cast hge))
    · exact h.comparisons _ hi.le j ((h.idx _ hi.le).1.trans hj)
        ((h.idx _ hi.le).2.2.1.trans hj) (by simpa [right,hi.ne])

lemma maximum (i : ℕ) (hi : i ≤ N) (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ m) :
    line data i j ≤ line data i (index best i) :=
  (le_total j (index best i)).elim (h.from_left i hi j hj) (fun h' => h.from_right i hi j h' hj')

end Verified
end Sharp.FO.Small.Env
