module

public import ProphetSecretary.Proofs.Games.FlowDeriv
public import ProphetSecretary.Proofs.Games.FlowAverage
public import ProphetSecretary.Proofs.Games.FlowIncome
public import ProphetSecretary.Proofs.Games.FlowCharge
public import ProphetSecretary.Proofs.Games.FlowEstimate
public import ProphetSecretary.Proofs.Games.FlowEndpoints
public import ProphetSecretary.Proofs.Games.FlowLimit
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-! Compare the two continuation values by averaging their positive
difference over pending sets. The derivative of the weights cancels
the drift from label deletions, leaving the expected charge. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Flow
open Game

variable {G : Game} {ν : Law} {B s : ℝ} {S A : State} {m N : ℕ}

private theorem average_continuous (h : regular G B) (hν : positiveMarks ν B)
    (hm : 1 ≤ m) (N : ℕ) (A : State) :
    ContinuousOn (average A (deficit G ν m N)) (Icc 0 1) := by
  have hl := regular_slots h hν hm N
  have hr := regular_right h hν m N
  unfold average
  apply continuousOn_finsetSum
  intro S _
  have hc : ContinuousOn (difference G ν m N S) (Icc 0 1) :=
    (Cut.continuous_v hl.1 hl.2.1 S).sub (Cut.continuous_v hr.1 hr.2.1 (back N S))
  have hw : Continuous (weight A S) := by unfold weight; fun_prop
  exact hw.continuousOn.mul (hc.sup continuousOn_const)

private theorem nonneg_charge (N : ℕ) (θ : ℝ) (S : State) (hs : 0 < s) :
    0 ≤ charge N θ S s := by
  unfold charge
  exact add_nonneg (le_max_right _ _) (by positivity)

private theorem deficit_right (eqn : ∀ (G : Game) (B : ℝ), regular G B → ∀ S : State,
      (S : Set ℕ) ⊆ G.active → ∀ s ∈ Ioc (0:ℝ) 1, equation G S s)
    (h : regular G B) (hν : positiveMarks ν B) (hm : 1 ≤ m)
    (hS : (S : Set ℕ) ⊆ (G.slots m N ν).active) (hs : s ∈ Ioo (0:ℝ) 1) :
    ∃ d, HasDerivWithinAt (deficit G ν m N S) d (Ici s) s ∧
      d - drift (fun T => deficit G ν m N T s) S s ≤
        (B+G.J) * charge N (ν.real univ/m) S s := by
  have hl := regular_slots h hν hm N
  have hr := regular_right h hν m N
  have hb : (back N S : Set ℕ) ⊆ (right G ν m N).active := back_sub (G := G) (ν := ν) (m := m) hS
  have hd := (hasDerivAt_income hl hS (eqn _ _ hl S hS) hs).fun_sub
    (hasDerivAt_income hr hb (eqn _ _ hr _ hb) hs)
  obtain ⟨d,hderiv,hcases⟩ := pos_right hd
  refine ⟨d,hderiv,?_⟩
  have hc := nonneg_charge N (ν.real univ/m) S hs.1
  rcases hcases with ⟨rfl,hx⟩|⟨rfl,hx⟩
  · have hz : deficit G ν m N S s = 0 := max_eq_right hx
    apply le_trans _ (mul_nonneg (add_nonneg h.1.1 h.1.2.1) hc)
    rw [sub_nonpos]
    unfold drift
    apply Finset.sum_nonneg
    intro i _
    simp only [hz,sub_zero]
    exact div_nonneg (le_max_right _ _) hs.1.le
  · exact (sub_le_iff_le_add'.mpr (income_le h hν hm hS hs hx)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h.1.2.1) hc)

theorem finite_reverse (eqn : ∀ (G : Game) (B : ℝ), regular G B → ∀ S : State,
    (S : Set ℕ) ⊆ G.active → ∀ s ∈ Ioc (0:ℝ) 1, equation G S s) : FiniteReverse := by
  intro G ν B h hfin hν m N hm hN
  have ha : (G.slots m N ν).active.Finite :=
    (finite_Iio N).union (hfin.image fun i => N+i)
  let A := ha.toFinset
  have hA : (A : Set ℕ) = (G.slots m N ν).active := ha.coe_toFinset
  have hr : Finset.range N ⊆ A := fun _ hi =>
    ha.mem_toFinset.mpr (.inl (Finset.mem_range.mp hi))
  have hK := add_nonneg h.1.1 h.1.2.1
  have hγ : 0 ≤ ν.real univ := measureReal_nonneg
  have hav : average A (deficit G ν m N) 1 ≤ average A (deficit G ν m N) 0 +
      Slots.error (B+G.J) (ν.real univ) m := by
    refine integrate_charge (average_continuous h hν hm N A) hK hγ hm hN ?_
    intro s hs
    have hd (S : State) (hS : S ⊆ A) := deficit_right eqn h hν hm
      ((Finset.coe_subset.mpr hS).trans hA.subset) hs
    choose! d hd hle using hd
    refine ⟨_,average_deriv hs hd,?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (charge_le hr
      (div_nonneg hγ (Nat.cast_nonneg m)) hs) hK)
    rw [average, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro S hS
    rw [mul_left_comm (B+G.J)]
    exact mul_le_mul_of_nonneg_left (hle S (Finset.mem_powerset.mp hS))
      (mul_nonneg (pow_nonneg hs.1.le _) (pow_nonneg (sub_nonneg.mpr hs.2.le) _))
  rw [average_one,average_zero,deficit_zero,zero_add,deficit_one hA] at hav
  exact sub_le_iff_le_add'.mp ((le_max_left _ _).trans hav)

end Sharp.PS.Flow
