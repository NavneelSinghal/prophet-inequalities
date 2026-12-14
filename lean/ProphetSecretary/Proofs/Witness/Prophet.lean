module

public import ProphetSecretary.Proofs.Witness.Law
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Real Sharp.IID.Finite
open scoped Classical ENNReal BigOperators

namespace Sharp.PS.Witness

/-- All n random prizes are below b. -/
def miss (b : ℝ) : Set (Fin n → ℝ) := univ.pi (fun _ => Iio b)
def draws := Measure.pi (fun _ : Fin n => μ)

theorem miss_meas (b : ℝ) : MeasurableSet (miss b) :=
  .pi (countable_univ) (fun _ _ => measurableSet_Iio)

theorem hit (b : ℝ) : draws.real (miss b)ᶜ = 1 - (μ.real (Iio b))^n := by
  let := offer.1
  unfold draws
  rw [probReal_compl_eq_one_sub (miss_meas _), measureReal_def, miss, Measure.pi_pi]
  simp [measureReal_def]

theorem hit_le_top {b : ℝ} {x : Fin n → ℝ} (hx : x ∈ (miss b)ᶜ) :
    b ≤ top (d:ℝ) x := by
  by_contra! h
  apply hx
  intro i _
  exact lt_of_le_of_lt (le_csSup (((finite_range x).insert _).bddAbove)
    (mem_insert_of_mem _ (mem_range_self i))) h

def gain (j : ℕ) (x : Fin n → ℝ) :=
  (miss (y j))ᶜ.indicator (fun _ => (y j:ℝ) - level j) x

theorem increment (j : ℕ) : 0 ≤ (y j:ℝ) - level j :=
  sub_nonneg.mpr (Nat.cast_le.mpr (level_mono.monotone (Nat.le_succ j)))

/-- Telescoping the ladder of intermediate prizes bounds their contribution
both by the online-independent maximum and by the last intermediate prize. -/
theorem ladder (k : ℕ) (x : Fin n → ℝ) :
    d + ∑ j ∈ Finset.range k, gain j x ≤ min (level k : ℝ) (top (d:ℝ) x) := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, level]
    exact le_min le_rfl (le_csSup (((finite_range x).insert _).bddAbove) (mem_insert _ _))
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, level]
    have hl := ih.trans (min_le_left _ _)
    by_cases h : x ∈ (miss (y k))ᶜ
    · rw [gain, indicator_of_mem h]
      exact le_trans (by linarith : _ ≤ (y k:ℝ)) (le_min le_rfl (hit_le_top h))
    · rw [gain, indicator_of_notMem h, add_zero]
      exact le_min (by linarith [increment k]) (ih.trans (min_le_right _ _))

def bonus : ℝ := H - 1500000000000000000

theorem jackpot : 1000000000000000000 - 200000000 ≤
    draws.real (miss H)ᶜ * bonus := by
  have hh (k : ℕ) : (1-p)^k ≤ 1 - k*p + (k:ℝ)^2*p^2/2 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      refine (mul_le_mul_of_nonneg_right ih (show 0 ≤ 1-p by norm_num [p,S])).trans ?_
      have : 0 ≤ (k:ℝ)^2 * p^3 := by have := hp; positivity
      linarith [sq_nonneg p]
  rw [hit, jackpot_failure]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sub_le_sub_left (hh n) 1)
    (show 0 ≤ bonus by norm_num [bonus,H]))
  norm_num [bonus,H,n,p,S]

def tail (j : ℕ) := ((y j:ℝ) - level j) * (1 - (1 - ((m:ℝ)-j)*a)^n)

theorem prophet_lower : d + ∑ j ∈ Finset.range m, tail j +
    (1000000000000000000 - 200000000) ≤ P μ d n := by
  let := offer.1
  let : IsProbabilityMeasure draws := by unfold draws; infer_instance
  let f := (miss H)ᶜ.indicator (fun _ => bonus)
  have hf : Integrable f draws := (integrable_const _).indicator (miss_meas _).compl
  have hi (j : ℕ) : Integrable (gain j) draws :=
    (integrable_const _).indicator (miss_meas _).compl
  have htop : Integrable (top (n:=n) d) draws :=
    top_integrable (X:=fun _ => μ) (fun _ => offer) _
  have hle : (∫ x, d + ∑ j ∈ Finset.range m, gain j x + f x ∂draws) ≤ P μ d n := by
    refine integral_mono (((integrable_const _).add
      (integrable_finsetSum _ (fun j _ => hi j))).add hf) htop ?_
    intro x
    simp only [f]
    by_cases h : x ∈ (miss H)ᶜ
    · rw [indicator_of_mem h]
      have ht := hit_le_top h
      have hm : (level m:ℝ) ≤ 1500000000000000000 := by
        exact_mod_cast (by decide : level m ≤ 1500000000000000000)
      unfold bonus
      linarith [(ladder m x).trans (min_le_left _ _)]
    · rw [indicator_of_notMem h, add_zero]
      exact (ladder m x).trans (min_le_right _ _)
  unfold f at hle
  rw [integral_add (f:=fun x => (d:ℝ) + ∑ j ∈ Finset.range m, gain j x) ((integrable_const _).add (integrable_finsetSum _ (fun j _ => hi j))) hf,
    integral_add (integrable_const _) (integrable_finsetSum _ (fun j _ => hi j)),
    integral_const, probReal_univ, one_smul,
    integral_finsetSum _ (fun j _ => hi j),
    integral_indicator_const bonus (miss_meas _).compl, smul_eq_mul] at hle
  refine le_trans (add_le_add (add_le_add le_rfl (Finset.sum_le_sum ?_)) jackpot) hle
  intro j hj
  unfold gain tail
  rw [integral_indicator_const _ (miss_meas _).compl, smul_eq_mul, hit, mul_comm _ ((y j:ℝ)-_)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (pow_le_pow_left₀ measureReal_nonneg (failure (Finset.mem_range.mp hj)) _) _) (increment _)

end Sharp.PS.Witness
