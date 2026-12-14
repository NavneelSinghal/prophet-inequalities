module

public import ProphetSecretary.Proofs.Fixed.GainMarginal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The estimates for the chord and the running contribution in
fix.tex:591–602. We prove the chord inequality for the generating
polynomial by multiplying its linear factors one at a time. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Fixed.Gain
open Loss Reduction

variable {F : Reduction} {A S : Finset ℕ} {i : ℕ}

theorem gen_all (h : F.base) : gen F (finite h).toFinset 1 = exp F.l := by
  simpa [gen] using odds_prod h

theorem gen_mono (h : F.base) (hS : ↑S ⊆ F.labels) (hA : A ⊆ S)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : gen F A x ≤ gen F S y := by
  have hh (i : ℕ) (hi : i ∈ S) : 1 ≤ 1+F.E.odds i*y :=
    le_add_of_nonneg_right (mul_nonneg (odds_pos h (hS hi)).le (hx.trans hxy))
  refine le_trans (b := gen F A y) ?_
    (Finset.prod_le_prod_of_subset_of_one_le₀ hA
      (fun i hi => zero_le_one.trans (hh i (hA hi))) (fun i hi _ => hh i hi))
  apply Finset.prod_le_prod₀
  · intro i hi
    exact add_nonneg zero_le_one (mul_nonneg (odds_pos h (hS (hA hi))).le hx)
  · intro i hi
    gcongr
    exact (odds_pos h (hS (hA hi))).le

theorem all_sub (h : F.base) : ↑(finite h).toFinset ⊆ F.labels := by simp

theorem sub_all (h : F.base) (hA : ↑A ⊆ F.labels) : A ⊆ (finite h).toFinset :=
  fun _ hj => (finite h).mem_toFinset.mpr (hA hj)

theorem sub_erase (hA : ↑A ⊆ F.labels) (i : ℕ) : ↑(A.erase i) ⊆ F.labels :=
  fun _ hi => hA (Finset.mem_of_mem_erase hi)

theorem gen_chord (h : F.base) (hA : ↑A ⊆ F.labels) {z : ℝ} (hz : z ∈ Icc 0 1) :
    gen F A z ≤ 1+(gen F A 1-1)*z := by
  induction A using Finset.induction_on with
  | empty => simp [gen]
  | @insert i A hi ih =>
    have hK := odds_pos h (hA (Finset.mem_insert_self _ _))
    have hA' : ↑A ⊆ F.labels := fun _ hj => hA (Finset.mem_insert_of_mem hj)
    have h₁ := mul_le_mul_of_nonneg_left (ih hA')
      (add_nonneg zero_le_one (mul_nonneg hK.le hz.1))
    have h₂ := mul_nonneg (mul_nonneg hK.le (sub_nonneg.mpr (gen_ge_one h hA' zero_le_one)))
      (mul_nonneg hz.1 (sub_nonneg.mpr hz.2))
    unfold gen at *
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    linarith only [h₁,h₂]

theorem duration_le (h : F.base) (hA : ↑A ⊆ F.labels) :
    duration F A ≤ 1+odds F.l/2 := by
  have hh := gen_mono h (all_sub h) (sub_all h hA) zero_le_one le_rfl
  rw [gen_all h] at hh
  calc
    _ ≤ ∫ z in (0:ℝ)..1, 1+odds F.l*z := by
      apply intervalIntegral.integral_mono_on zero_le_one (gen_int F _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro z hz
      exact (gen_chord h hA hz).trans (add_le_add_right
        (mul_le_mul_of_nonneg_right (sub_le_sub_right hh 1) hz.1) _)
    _ = _ := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, integral_id]
      simp only [smul_eq_mul]
      ring

theorem gen_deriv (F : Reduction) (S : Finset ℕ) (z : ℝ) :
    HasDerivAt (gen F S) (∑ i ∈ S, F.E.odds i*gen F (S.erase i) z) z := by
  have hh := HasDerivAt.fun_finsetProd (u := S)
    (f := fun i z => 1+F.E.odds i*z) (f' := F.E.odds) (x := z) (fun i _ => by
      simpa using ((hasDerivAt_id' z).const_mul (F.E.odds i)).const_add 1)
  unfold gen
  simpa only [smul_eq_mul, mul_comm] using hh

theorem prize_total (F : Reduction) (S : Finset ℕ) :
    (∑ i ∈ S, F.E.odds i * duration F (S.erase i)) = gen F S 1 - 1 := by
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun z => ∑ i ∈ S, F.E.odds i*gen F (S.erase i) z)
    (a := 0) (b := 1) (fun z _ => gen_deriv F S z)
    (Continuous.intervalIntegrable (by unfold gen; fun_prop) _ _)
  rw [intervalIntegral.integral_finsetSum (f := fun i z => F.E.odds i*gen F (S.erase i) z)
      (fun i _ => (gen_int F _).const_mul _),
    show gen F S 0 = 1 by simp [gen]] at hh
  simpa only [duration, intervalIntegral.integral_const_mul] using hh

def discount (F : Reduction) (H : ℝ) (S : Finset ℕ) :=
  ∑ i ∈ S, F.E.odds i*(H-F.e i)*duration F (S.erase i)

theorem uniform_excess (F : Reduction) (H s : ℝ) (S : Finset ℕ) :
    b F s S = s*duration F S + H*(gen F S 1-1) - discount F H S := by
  unfold b discount
  rw [← prize_total F S, Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem b_ge (h : F.base) (hA : ↑A ⊆ F.labels) (he : ∀ i ∈ F.labels, 0 ≤ F.e i)
    {s : ℝ} (hs : 0 ≤ s) : s ≤ b F s A := by
  unfold b
  apply le_add_of_le_of_nonneg (le_mul_of_one_le_right hs (duration_ge_one h hA))
  exact Finset.sum_nonneg fun i hi => mul_nonneg
    (mul_nonneg (odds_pos h (hA hi)).le (he i (hA hi)))
    (zero_le_one.trans (duration_ge_one h (sub_erase hA i)))

theorem chord_bound (h : F.base) (hA : ↑A ⊆ F.labels) {H : ℝ}
    (he : ∀ i ∈ F.labels, F.e i ∈ Icc 0 H) :
    b F 1 (finite h).toFinset - b F F.a A ≤ F.Lavg H * (1-F.a) := by
  have hα := sub_pos.mpr (a_mem h).2
  have hmin := b_ge h hA (fun i hi => (he i hi).1) (a_mem h).1.le
  have hs : (∑ i ∈ (finite h).toFinset, σ F.a (F.E.kᵢ i)*(H-F.e i))*(1-F.a) ≤
      discount F H (finite h).toFinset := by
    unfold discount
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hi' := (finite h).mem_toFinset.mp hi
    have hK := odds_pos h hi'
    have hE := sub_nonneg.mpr (he i hi').2
    have hσ : σ F.a (F.E.kᵢ i) ≤ F.E.odds i*(1/(1-F.a)) := by
      unfold σ
      rw [odds_eq h hi']
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) hK.le
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hσ hE) hα.le) ?_
    refine le_trans (le_of_eq ?_) (le_mul_of_one_le_right (mul_nonneg hK.le hE)
      (duration_ge_one h (sub_erase (all_sub h) i)))
    field_simp
  have hL : 1+(1/2+H)*odds F.l/(1-F.a) ≤ Lstar F.l F.a H := le_max_left _ _
  have hL' := mul_le_mul_of_nonneg_right hL hα.le
  rw [add_mul, div_mul_cancel₀ _ hα.ne'] at hL'
  unfold Lavg
  rw [finite_sum (finite h) (fun i => σ F.a (F.E.kᵢ i)*(H-F.e i)),
    uniform_excess F H 1, gen_all h]
  have hD := duration_le h (all_sub h)
  unfold odds at hD hL'
  linarith only [hmin, hs, hL', hD]

end Sharp.Fixed.Gain
