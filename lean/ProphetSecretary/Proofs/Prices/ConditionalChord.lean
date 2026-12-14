module

public import ProphetSecretary.Proofs.Prices.ConditionalGenerating
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The generating function lies below its chord on the unit interval,
ran.tex:915–925 and 939–941. Each additional linear factor is
nonnegative and nondecreasing. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Prices.Conditional.Plan
open PS.Flow

variable {P : Plan} {S A : State} {u v z w : ℝ}

theorem gen_ge (h : P.Good S) (hu : 0 ≤ u) (hz : 0 ≤ z) : 1 ≤ P.gen S u z :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_exp (mul_nonneg (mul_nonneg h.l hu) hz))
    (Finset.one_le_prod₀ fun i hi => le_add_of_nonneg_right (mul_nonneg (h.k i hi) hz))

theorem gen_mono (h : P.Good S) (hA : A ⊆ S) (hu : 0 ≤ u) (huv : u ≤ v)
    (hz : 0 ≤ z) (hzw : z ≤ w) : P.gen A u z ≤ P.gen S v w := by
  have hw (i : ℕ) (hi : i ∈ S) : 1 ≤ 1 + P.k i*w :=
    le_add_of_nonneg_right (mul_nonneg (h.k i hi) (hz.trans hzw))
  have hz' (i : ℕ) (hi : i ∈ A) : 0 ≤ 1 + P.k i*z :=
    add_nonneg zero_le_one (mul_nonneg (h.k i (hA hi)) hz)
  unfold gen
  refine mul_le_mul (exp_le_exp.mpr ?_) ?_ (Finset.prod_nonneg hz') (exp_pos _).le
  · exact mul_le_mul (mul_le_mul_of_nonneg_left huv h.l) hzw hz
      (mul_nonneg h.l (hu.trans huv))
  · exact (Finset.prod_le_prod₀ hz' (fun i hi =>
      add_le_add_right (mul_le_mul_of_nonneg_left hzw (h.k i (hA hi))) _)).trans
        (Finset.prod_le_prod_of_subset_of_one_le₀ hA
          (fun i hi => zero_le_one.trans (hw i (hA hi))) (fun i hi _ => hw i hi))

theorem b_nonneg (h : P.Good S) (hu : 0 ≤ u) (hz : 0 ≤ z) : 0 ≤ P.b S u z :=
  add_nonneg (mul_nonneg (mul_nonneg hu h.r) (zero_le_one.trans (gen_ge h hu hz)))
    (Finset.sum_nonneg fun _ hi => mul_nonneg (h.c _ hi)
      (zero_le_one.trans (gen_ge (h.sub (Finset.erase_subset _ _)) hu hz)))

theorem b_mono (h : P.Good S) (hA : A ⊆ S) (hu : 0 ≤ u) (huv : u ≤ v)
    (hz : 0 ≤ z) (hzw : z ≤ w) : P.b A u z ≤ P.b S v w := by
  unfold b
  apply add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right huv h.r)
    (gen_mono h hA hu huv hz hzw) (zero_le_one.trans (gen_ge (h.sub hA) hu hz))
    (mul_nonneg (hu.trans huv) h.r))
  refine le_trans (Finset.sum_le_sum (g := fun j => P.c j*P.gen (S.erase j) v w) ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg hA (fun j hj _ => mul_nonneg (h.c j hj)
      (zero_le_one.trans (gen_ge (h.sub (Finset.erase_subset _ _))
        (hu.trans huv) (hz.trans hzw)))))
  exact fun j hj => mul_le_mul_of_nonneg_left
    (gen_mono (h.sub (Finset.erase_subset _ _)) (Finset.erase_subset_erase j hA) hu huv hz hzw)
    (h.c j (hA hj))

theorem B_mono (h : P.Good S) (hA : A ⊆ S) (hu : 0 ≤ u) (huv : u ≤ v) :
    P.B A u ≤ P.B S v :=
  intervalIntegral.integral_mono_on zero_le_one ((P.b_z _ _).intervalIntegrable _ _)
    ((P.b_z _ _).intervalIntegrable _ _) fun _ hz => b_mono h hA hu huv hz.1 le_rfl

theorem eligible_anti (h : P.Good S) (hA : A ⊆ S) (hu : 0 ≤ u) (huv : u ≤ v) :
    P.eligible S v ≤ P.eligible A u := by
  unfold eligible ind
  split_ifs with hs ha ha
  · exact le_rfl
  · exact (ha ((B_mono h hA hu huv).trans_lt hs)).elim
  · exact zero_le_one
  · exact le_rfl

theorem gen_chord (h : P.Good S) (hu : 0 ≤ u) (hz : z ∈ Icc 0 1) :
    P.gen S u z ≤ 1+(P.gen S u 1-1)*z := by
  induction S using Finset.induction_on with
  | empty =>
    have hh := convexOn_exp.2 (mem_univ (P.l*u)) (mem_univ (0:ℝ))
      hz.1 (sub_nonneg.mpr hz.2) (add_sub_cancel ..)
    simp only [smul_eq_mul, mul_zero,add_zero,exp_zero,mul_one] at hh
    simp only [gen,Finset.prod_empty,mul_one]
    rw [mul_comm z (P.l*u)] at hh
    linarith only [hh]
  | @insert i S hi ih =>
    have hS := h.sub (Finset.subset_insert i S)
    have hk := h.k i (Finset.mem_insert_self i S)
    have h₀ := mul_le_mul_of_nonneg_left (ih hS)
      (add_nonneg zero_le_one (mul_nonneg hk hz.1))
    have h₁ := mul_nonneg (mul_nonneg hk (sub_nonneg.mpr (gen_ge hS hu zero_le_one)))
      (mul_nonneg hz.1 (sub_nonneg.mpr hz.2))
    rw [P.gen_insert hi, P.gen_insert hi]
    linarith only [h₀,h₁]

theorem b_endpoint (h : P.Good S) (hu : 0 ≤ u) :
    P.B S u + u*P.r*(P.gen S u 1-1)/2 ≤ P.b S u 1 := by
  let c := u*P.r*(P.gen S u 1-1)
  have hc : Continuous (fun z : ℝ => P.b S u 1-c*(1-z)) := by fun_prop
  have hh : P.B S u ≤ ∫ z in (0:ℝ)..1, P.b S u 1-c*(1-z) := by
    refine intervalIntegral.integral_mono_on zero_le_one ((P.b_z _ _).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _) ?_
    intro z hz
    have hh := mul_le_mul_of_nonneg_left (gen_chord h hu hz) (mul_nonneg hu h.r)
    have hs : (∑ i ∈ S, P.c i*P.gen (S.erase i) u z) ≤
        ∑ i ∈ S, P.c i*P.gen (S.erase i) u 1 :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (gen_mono (h.sub (Finset.erase_subset i _)) le_rfl hu le_rfl hz.1 hz.2) (h.c i hi)
    unfold b c
    linarith only [hh,hs]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const,integral_id,
    smul_eq_mul,smul_eq_mul] at hh
  unfold c at hh
  linarith only [hh]

theorem gen_avg (P : Plan) (S : State) (u : ℝ) :
    avg S u (fun A => P.gen A u 1) = P.gen S 1 u := by
  simpa only [mul_one] using P.gen_thin S 1 1 u

end Sharp.Prices.Conditional.Plan
