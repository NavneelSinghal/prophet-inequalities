module

public import ProphetSecretary.Proofs.Fixed.GainCoupling
public import ProphetSecretary.Proofs.Fixed.GainSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The left side of the triangle in fix.tex:529–544. We use the
upper bound on the tangent from fix.tex:600–618 directly on each
left secant. The loss of label i has conditional probability 1-p i
and costs at most its individual contribution to the tangent. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Fixed.Gain
open Loss Reduction

variable {F : Reduction} {A B S : Finset ℕ} {i : ℕ} {H s : ℝ} {p : ℕ → ℝ}

theorem b_mono (h : F.base) (he : ∀ i ∈ F.labels, 0 ≤ F.e i) (hB : ↑B ⊆ F.labels)
    (hA : A ⊆ B) (hs : 0 ≤ s) : b F s A ≤ b F s B := by
  unfold b
  apply add_le_add (mul_le_mul_of_nonneg_left (duration_mono h hB hA) hs)
  refine le_trans (Finset.sum_le_sum (g := fun j =>
    F.E.odds j * F.e j * duration F (B.erase j)) ?_) ?_
  · intro j hj
    exact mul_le_mul_of_nonneg_left (duration_mono h (sub_erase hB j)
      (Finset.erase_subset_erase j hA))
      (mul_nonneg (odds_pos h (hB (hA hj))).le (he _ (hB (hA hj))))
  · exact Finset.sum_le_sum_of_subset_of_nonneg hA (fun j hj _ => mul_nonneg
      (mul_nonneg (odds_pos h (hB hj)).le (he j (hB hj)))
      (zero_le_one.trans (duration_ge_one h (sub_erase hB j))))

theorem b_time (F : Reduction) (S : Finset ℕ) (s t : ℝ) :
    b F t S - b F s S = (t-s)*duration F S := by unfold b; ring

theorem b_missing (h : F.base) (hA : ↑A ⊆ F.labels) (hB : ↑B ⊆ F.labels)
    (he : ∀ i ∈ F.labels, F.e i ∈ Icc 0 H) :
    b F F.a A - b F F.a B ≤ ∑ i ∈ A, changeBound F H i * (1-ind (i ∈ B)) := by
  suffices hh : b F F.a (A ∪ B) - b F F.a B ≤
      ∑ i ∈ A, changeBound F H i * (1-ind (i ∈ B)) by
    have hu : ↑(A ∪ B) ⊆ F.labels := by
      rw [Finset.coe_union]
      exact union_subset hA hB
    exact (sub_le_sub_right (b_mono h (fun i hi => (he i hi).1) hu
      Finset.subset_union_left (a_mem h).1.le) _).trans hh
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    have hi' := hA (Finset.mem_insert_self i A)
    have hA' : ↑A ⊆ F.labels := fun _ hj => hA (Finset.mem_insert_of_mem hj)
    have hu : ↑(A ∪ B) ⊆ F.labels := by
      rw [Finset.coe_union]
      exact union_subset hA' hB
    rw [Finset.insert_union, Finset.sum_insert hi]
    by_cases hmem : i ∈ B
    · rw [Finset.insert_eq_of_mem (Finset.mem_union_right A hmem)]
      simpa [ind,hmem] using ih hA'
    · have hnot : i ∉ A ∪ B := by simp [hi,hmem]
      simp only [show ind (i ∈ B) = 0 by simp [ind,hmem], sub_zero, mul_one]
      linarith only [ih hA', b_change h hu hi' hnot he]

theorem left_mean (h : F.base) (hA : ↑A ⊆ F.labels)
    (he : ∀ i ∈ F.labels, F.e i ∈ Icc 0 H) (hH : 0 ≤ H) (hs : s ≤ F.a)
    (hp : ∀ i ∈ (finite h).toFinset, p i ∈ Icc 0 1)
    (hleft : ∀ i ∈ A, 1-p i ≤ (F.a-s)*(1/F.a+F.E.odds i)) :
    b F F.a A - expect p (finite h).toFinset (b F s) ≤ (F.a-s)*F.Lavg H := by
  let S := (finite h).toFinset
  let loss := fun i B => changeBound F H i * (1-ind (i ∈ (B : Finset ℕ)))
  let c := (F.a-s)*(1+odds F.l/2)
  have hd := sub_nonneg.mpr hs
  have ha := (a_mem h).1
  have hh : expect p S (fun B => b F F.a A - b F s B) ≤
      expect p S (fun B => c + ∑ i ∈ A, loss i B) := by
    apply expect_mono hp
    intro B hB
    have hB' : ↑B ⊆ F.labels := fun _ hj => (finite h).mem_toFinset.mp (hB hj)
    have ht := mul_le_mul_of_nonneg_left (duration_le h hB') hd
    unfold c loss
    linarith only [ht,b_time F B s F.a,b_missing h hA hB' he]
  rw [expect_sub, expect_const, expect_add, expect_const, expect_sum p S A loss] at hh
  refine hh.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (tangent_bound h he hH) hd))
  rw [mul_add, Finset.mul_sum]
  apply add_le_add le_rfl
  refine le_trans (Finset.sum_le_sum (g := fun i =>
    (F.a-s)*((1/F.a+F.E.odds i)*changeBound F H i)) ?_) ?_
  · intro i hi
    have hiS := sub_all h hA hi
    unfold loss
    rw [expect_mul, expect_sub, expect_const, expect_mem p hiS]
    exact (mul_le_mul_of_nonneg_left (hleft i hi)
      (changeBound_nonneg h (hA hi) he)).trans_eq (by ring)
  · apply Finset.sum_le_sum_of_subset_of_nonneg (sub_all h hA)
    intro i hi _
    have hi' := (finite h).mem_toFinset.mp hi
    exact mul_nonneg hd (mul_nonneg (add_nonneg (by positivity) (odds_pos h hi').le)
      (changeBound_nonneg h hi' he))

end Sharp.Fixed.Gain
