module

public import ProphetSecretary.Proofs.Games.Clip
public import ProphetSecretary.Proofs.Finite.ClockValue
import Mathlib.Tactic.Linarith

/-! The auxiliary game on independent clipped draws. The continuation
value is still the original Bellman value. Its one-step increase, plus
the payment for the current label, has mean at most zero. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical ENNReal Sharp.Cloud

namespace Sharp.PS.Clip
open Sharp.PS.Finite

variable {n : ℕ} {X : Family n}

/-- Gain including the payment for reaching the next label. -/
def paidGain (X : Family n) (S : Finset (Fin n)) (a : Fin n) (y : ℝ) :=
  gain X S a y + payment X a

theorem paidGain_int (hX : ∀ i, Offer (X i)) (S : Finset (Fin n)) (a : Fin n) :
    Integrable (paidGain X S a) (offers X a) := by
  have := (offer hX a).1
  exact (((offer hX a).2.2.sup (integrable_const _)).sub (integrable_const _)).add
    (integrable_const _)

theorem paidGain_mean (hX : ∀ i, Offer (X i)) (S : Finset (Fin n)) (a : Fin n) :
    (∫ y, paidGain X S a y ∂offers X a) = meanGain X S a := by
  have := (offer hX a).1
  have := (hX a).1
  let w := bellman X (S.erase a)
  have hw : w ≤ cap X a := bellman_mono hX
    (Finset.erase_subset_erase a (Finset.subset_univ S))
  have hi : Integrable (fun y => max y w) (offers X a) :=
    (offer hX a).2.2.sup (integrable_const _)
  have hi' : Integrable (fun y => max y w) (X a) := (hX a).2.2.sup (integrable_const _)
  have hg : Integrable (fun y => max y w - bellman X S) (offers X a) :=
    hi.sub (integrable_const _)
  unfold paidGain meanGain gain
  rw [integral_add hg (integrable_const _),
    integral_sub hi (integrable_const _), integral_sub hi' (integrable_const _), one_step hX a hw]
  simp only [integral_const,probReal_univ,one_smul]
  linarith

def paidStep (X : Family n) (r : Rule n) (σ : Order n) (i : Fin n) (z : Draw n) :=
  (live r σ i.val).indicator (fun z => paidGain X (unseen σ i.val) (σ i) (z.1 (σ i))) z

theorem paidStep_int (hX : ∀ i, Offer (X i)) (r : Rule n) (σ : Order n) (i : Fin n) :
    Integrable (paidStep X r σ i) (draws (offers X)) := by
  have : ∀ j, IsProbabilityMeasure (offers X j) := fun j => (offer hX j).1
  exact (((measurePreserving_eval (offers X) (σ i)).integrable_comp_of_integrable
    (paidGain_int hX _ _)).comp_fst uniform).indicator (live_meas ..)

/-- Conditional on the past, averaging over which pending label arrives
next cancels the average gain, including the payment. -/
theorem expected_paidStep (hX : ∀ i, Offer (X i)) (r : Rule n) (i : Fin n) :
    ∑ τ : Order n, (∫ z, paidStep X r τ i z ∂draws (offers X)) = 0 := by
  have := prob_draws (offer hX)
  let w := fun τ : Order n => (live r τ i.val).indicator (fun _ => (1:ℝ))
  have eqn (τ : Order n) : (∫ z, paidStep X r τ i z ∂draws (offers X)) =
      meanGain X (unseen τ i.val) (τ i) * ∫ z, w τ z ∂draws (offers X) := by
    have e : paidStep X r τ i = fun z =>
        paidGain X (unseen τ i.val) (τ i) (z.1 (τ i)) * w τ z := by
      funext z
      by_cases hz : z ∈ live r τ i.val <;> simp [paidStep, w, hz]
    have hi := paidStep_int hX r τ i
    rw [e] at hi ⊢
    rw [← paidGain_mean hX]
    refine integral_fresh (offers X) (offer hX) (τ i) (w τ) _ ?_
      ((integrable_const 1).indicator (live_meas ..)) hi
    intro x y u hxy
    simp [w, Set.indicator, live_fresh r τ i x y u hxy]
  simp_rw [eqn]
  refine sum_gain_zero X hX i (fun τ => ∫ z, w τ z ∂draws (offers X)) ?_
  intro τ j hj
  simp only [w, live_swap r τ i j hj]

/-- At the stopping label the player still receives its payment.
The potential differences telescope over all positions. -/
theorem reward_bound (X : Family n) (r : Rule n) (σ : Order n) (z : Draw n)
    (p : Fin n → Prop) (hp : ∀ i, p (σ i) → z ∈ live r σ i.val) :
    reward r σ z.1 z.2 + (∑ a, payment X a * ind (p a)) ≤
      bellman X Finset.univ + ∑ i, paidStep X r σ i z := by
  have hs (i : Fin n) : (potential X r σ (i.val+1) z - potential X r σ i.val z) +
      payment X (σ i) * ind (p (σ i)) ≤ paidStep X r σ i z := by
    have hb := (potential_bound X r σ i z).1
    unfold paidStep
    unfold upperStep at hb
    by_cases hz : z ∈ live r σ i.val
    · rw [indicator_of_mem hz] at hb ⊢
      unfold paidGain
      apply add_le_add (sub_le_iff_le_add'.mpr hb)
      unfold ind
      split <;> simp [payment_nonneg]
    · rw [indicator_of_notMem hz] at hb ⊢
      rw [ind,ite_eq_right (mt (hp i) hz),mul_zero,add_zero]
      exact sub_nonpos.mpr (by simpa using hb)
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hs i)
  rw [Finset.sum_add_distrib,Fin.sum_univ_eq_sum_range
    (fun k => potential X r σ (k+1) z - potential X r σ k z),
    Finset.sum_range_sub (fun k => potential X r σ k z),potential_end,potential_zero,
    Equiv.sum_comp σ (fun a => payment X a * ind (p a))] at he
  linarith

theorem prefix_bound (hX : ∀ i, Offer (X i)) (r : Rule n) (f : Order n → Draw n → ℝ)
    (hi : ∀ σ, Integrable (f σ) (draws (offers X)))
    (hb : ∀ σ z, f σ z ≤ bellman X Finset.univ + ∑ i, paidStep X r σ i z) :
    (∑ σ, ∫ z, f σ z ∂draws (offers X)) ≤ (Fintype.card (Order n) : ℝ) * secretary X := by
  have := prob_draws (offer hX)
  have he (σ) : (∫ z, f σ z ∂draws (offers X)) ≤
      bellman X Finset.univ + ∑ i, ∫ z, paidStep X r σ i z ∂draws (offers X) := by
    have hj := integrable_finsetSum Finset.univ (fun i _ => paidStep_int hX r σ i)
    have h := integral_mono (hi σ) ((integrable_const _).add hj) (hb σ)
    simp only [Pi.add_apply] at h
    rw [integral_add (integrable_const _) hj,
      integral_finsetSum _ (fun i _ => paidStep_int hX r σ i)] at h
    simpa using h
  refine (Finset.sum_le_sum (s := Finset.univ) (fun σ _ => he σ)).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_comm]
  simp [expected_paidStep hX,secretary_eq X hX]
end Sharp.PS.Clip
