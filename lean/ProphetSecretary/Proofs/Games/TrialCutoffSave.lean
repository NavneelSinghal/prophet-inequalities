module

public import ProphetSecretary.Proofs.Games.TrialCutoffData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A lower bound on the time saved by pending labels. We use the
leave-one-out bound in cap.tex directly, without sorting the clocks.
A stream contributes its rate times the remaining time. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Cutoff
open Game

structure Budget (E : Normal) where
  F : Finset ℕ
  sub : (F : Set ℕ) ⊆ E.ordinary.active
  f : ℕ → ℝ
  r : ℝ
  hf : ∀ i ∈ F, 0 ≤ f i
  hr : 0 ≤ r
  le : r + ∑ i ∈ F, f i ≤ E.d

namespace Budget
variable {E : Normal} (b : Budget E) {s : ℝ} {i : ℕ}

def total := b.r + ∑ i ∈ b.F, b.f i

def part (s : ℝ) (i : ℕ) (w : Sample) :=
  if 1-s < (w.1 i).1 then b.f i else 0

def load (s : ℝ) (w : Sample) := s*b.r + ∑ i ∈ b.F, b.part s i w

def rest (i : ℕ) (w : Sample) := E.d - (E.d*b.r + ∑ k ∈ b.F.erase i, b.part E.d k w)

def gain (i : ℕ) (w : Sample) :=
  min (b.f i) (max (b.rest i w - (1-(w.1 i).1)) 0)

def save (w : Sample) := b.r*(E.d - b.load E.d w) + ∑ i ∈ b.F, b.gain i w

theorem total_bounds : b.total ∈ Icc 0 E.d :=
  ⟨add_nonneg b.hr (Finset.sum_nonneg b.hf),b.le⟩

theorem part_bounds (hi : i ∈ b.F) (s : ℝ) (w : Sample) :
    b.part s i w ∈ Icc 0 (b.f i) := by
  unfold part
  split <;> simp [b.hf i hi]

theorem load_bounds (hs : s ∈ Icc (0:ℝ) 1) (w : Sample) :
    b.load s w ∈ Icc 0 b.total := by
  refine ⟨add_nonneg (mul_nonneg hs.1 b.hr)
    (Finset.sum_nonneg fun i hi => (b.part_bounds hi s w).1),?_⟩
  exact add_le_add (mul_le_of_le_one_left b.hr hs.2)
    (Finset.sum_le_sum fun i hi => (b.part_bounds hi s w).2)

theorem rest_eq (hi : i ∈ b.F) (w : Sample) :
    b.rest i w = E.d - b.load E.d w + b.part E.d i w := by
  unfold rest load
  rw [Finset.sum_erase_eq_sub hi]
  ring

theorem rest_bounds (h : E.valid) (hd : E.d ≤ 1) (hi : i ∈ b.F) (w : Sample) :
    b.rest i w ∈ Icc (b.f i) 1 := by
  have hd' := d_pos h
  have hm := Finset.erase_subset i b.F
  refine ⟨?_,(sub_le_self _ (add_nonneg (mul_nonneg hd'.le b.hr)
    (Finset.sum_nonneg fun k hk => (b.part_bounds (hm hk) E.d w).1))).trans hd⟩
  apply le_sub_iff_add_le.mpr
  rw [add_comm,add_assoc]
  have hl := b.le
  rw [← Finset.sum_erase_add _ _ hi] at hl
  exact (add_le_add (mul_le_of_le_one_left b.hr hd)
    (add_le_add (Finset.sum_le_sum fun k hk => (b.part_bounds (hm hk) E.d w).2) le_rfl)).trans hl

theorem gain_bounds (hi : i ∈ b.F) (w : Sample) :
    b.gain i w ∈ Icc 0 (b.part E.d i w) := by
  refine ⟨le_min (b.hf i hi) (le_max_right _ _),?_⟩
  unfold part
  split
  · exact min_le_left _ _
  next ht =>
    have hu : b.rest i w ≤ E.d :=
      sub_le_self _ (add_nonneg (mul_nonneg (b.total_bounds.1.trans b.total_bounds.2) b.hr)
        (Finset.sum_nonneg fun k hk =>
          (b.part_bounds (Finset.mem_erase.mp hk).2 E.d w).1))
    exact (min_le_right _ _).trans (max_le (by linarith) le_rfl)

theorem save_bounds (h : E.valid) (hd : E.d ≤ 1) (w : Sample) :
    b.save w ∈ Icc 0 (b.load E.d w) := by
  have hl := b.load_bounds ⟨(d_pos h).le,hd⟩ w
  have hu := hl.2.trans b.total_bounds.2
  refine ⟨add_nonneg (mul_nonneg b.hr (sub_nonneg.mpr hu))
    (Finset.sum_nonneg fun _ hi => (b.gain_bounds hi w).1),?_⟩
  exact add_le_add ((mul_le_mul_of_nonneg_left (sub_le_self _ hl.1) b.hr).trans_eq (mul_comm _ _))
    (Finset.sum_le_sum fun _ hi => (b.gain_bounds hi w).2)

/-- If a trial still wins, the interval from this clock to d covers
the sum saved. A positive contribution of a label outside the pending
set suffices on its own to give this inequality. -/
theorem save_le (h : E.valid) (hd : E.d ≤ 1) (w : Sample)
    (hs : b.load s w ≤ E.d-s) : b.save w ≤ E.d-s := by
  have hl := b.load_bounds ⟨(d_pos h).le,hd⟩ w
  by_cases hu : b.load E.d w ≤ E.d-s
  · exact (b.save_bounds h hd w).2.trans hu
  by_cases hp : ∀ i ∈ b.F, b.gain i w ≤ b.part s i w
  · refine le_trans (b := b.load s w) (add_le_add ?_ (Finset.sum_le_sum hp)) hs
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) b.hr
  push Not at hp
  obtain ⟨i,hi,hi'⟩ := hp
  have hg := (b.part_bounds hi s w).1.trans_lt hi'
  have ht : (w.1 i).1 ≤ 1-s := by
    by_contra! hlt
    rw [part,ite_eq_left hlt] at hi'
    exact hi'.not_ge (min_le_left _ _)
  have he : b.gain i w ≤ b.rest i w - (1-(w.1 i).1) := by
    have hu' := min_le_right (b.f i) (max (b.rest i w - (1-(w.1 i).1)) 0)
    exact (le_max_iff.mp hu').resolve_right hg.not_ge
  have hr := mul_le_mul_of_nonneg_left (sub_le_self E.d hl.1) b.hr
  have hf : (∑ k ∈ b.F.erase i, b.gain k w) ≤ ∑ k ∈ b.F.erase i, b.part E.d k w :=
    Finset.sum_le_sum fun k hk => (b.gain_bounds (Finset.mem_erase.mp hk).2 w).2
  unfold save
  rw [← Finset.sum_erase_add _ _ hi]
  unfold rest at he
  linarith

end Budget
end Sharp.PS.Cutoff
