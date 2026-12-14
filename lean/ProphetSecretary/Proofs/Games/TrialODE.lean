module

public import ProphetSecretary.Proofs.Games.TrialOperator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A differential inequality implies a one-step bound. We integrate in
the relative arrival time u, so the remaining time is s*(1-u). The
integrating factor is exactly the survival probability in the step. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Trial
open Flow

variable {G : Game} {B s u : ℝ} {S : State} {p f d : Field} {a : ℝ → ℝ}

private theorem remaining_mem (hs : s ∈ Ioc (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1) :
    s*(1-u) ∈ Ioo (0:ℝ) 1 :=
  ⟨mul_pos hs.1 (sub_pos.mpr hu.2),
    (mul_lt_of_lt_one_right hs.1 (sub_lt_self _ hu.1)).trans_le hs.2⟩

private theorem weighted_cont (G : Game) (hs : s ∈ Ioc (0:ℝ) 1)
    (hf : ContinuousOn (f S) (Icc 0 1)) :
    ContinuousOn (fun u => density G S s u * f S (s*(1-u))) (Icc 0 1) := by
  have he : Continuous (density G S s) := by unfold density; fun_prop
  refine he.continuousOn.mul (hf.comp (f := fun u => s*(1-u)) (by fun_prop) ?_)
  intro u hu
  exact ⟨mul_nonneg hs.1.le (sub_nonneg.mpr hu.2),
    (mul_le_of_le_one_right hs.1.le (sub_le_self 1 hu.1)).trans hs.2⟩

private theorem weighted_int (G : Game) (hs : s ∈ Ioc (0:ℝ) 1)
    (hf : ContinuousOn (f S) (Icc 0 1)) :
    Integrable (fun u => density G S s u * f S (s*(1-u))) uniform :=
  ((weighted_cont G hs hf).integrableOn_Icc).mono_set Ioc_subset_Icc_self

private theorem jump_int (G : Game) (hs : s ∈ Ioc (0:ℝ) 1) (hp : Measurable (p S))
    (hd : ContinuousOn (d S) (Icc 0 1)) (μ : Law) [IsFiniteMeasure μ] :
    Integrable (jump G p d S s) (uniform.prod μ) := by
  have hm : MeasurableSet {z : ℝ × ℝ | z.2 ≤ p S (s*(1-z.1))} :=
    measurableSet_le measurable_snd (hp.comp (by fun_prop))
  convert ((weighted_int G hs hd).comp_fst μ).indicator hm using 1
  funext z
  simp only [jump,Set.indicator,mem_ofPred_eq,mul_ite,mul_zero]

theorem good_of_cont (h : regular G B) (hS : (S : Set ℕ) ⊆ G.active) (hs : s ∈ Ioc (0:ℝ) 1)
    (hp : ∀ T, Measurable (p T)) (hd : ∀ T, ContinuousOn (d T) (Icc 0 1)) :
    Good G p d S s := by
  have : IsFiniteMeasure (ENNReal.ofReal s • G.ν) :=
    ⟨(h.2.2.2.smul ENNReal.ofReal_lt_top).1⟩
  refine ⟨jump_int G hs (hp _) (hd _) _,fun i hi => ?_⟩
  have := (h.1.2.2.1 i (hS hi)).1.1
  exact jump_int G hs (hp _) (hd _) _

private def rhs (G : Game) (p f d : Field) (S : State) (s u : ℝ) :=
  s * (density G S s u * f S (s*(1-u))) +
    (∫ x, jump G p d S s (u,x) ∂(ENNReal.ofReal s • G.ν)) +
      ∑ i ∈ S, ∫ x, jump G p d (S.erase i) s (u,x) ∂G.law i

private theorem rhs_spec (h : regular G B) (hS : (S : Set ℕ) ⊆ G.active)
    (hs : s ∈ Ioc (0:ℝ) 1) (hf : ContinuousOn (f S) (Icc 0 1))
    (hg : Good G p d S s) :
    IntegrableOn (rhs G p f d S s) (Icc 0 1) ∧
      (∫ u in (0:ℝ)..1, rhs G p f d S s u) = step G p f d S s := by
  have : IsFiniteMeasure G.ν := ⟨h.2.2.2.1⟩
  have h0 := (weighted_int G hs hf).const_mul s
  have h1 := hg.1.integral_prod_left
  have h2 (i : ℕ) (hi : i ∈ S) :
      Integrable (fun u => ∫ x, jump G p d (S.erase i) s (u,x) ∂G.law i) uniform := by
    have := (h.1.2.2.1 i (hS hi)).1.1
    exact (hg.2 i hi).integral_prod_left
  have hsum := integrable_finsetSum S h2
  constructor
  · rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (h0.add h1).add hsum
  rw [intervalIntegral.integral_of_le zero_le_one]
  change (∫ u, rhs G p f d S s u ∂uniform) = _
  unfold rhs step sourceTerm
  have hadd := h0.add h1
  simp only [Pi.add_def] at hadd
  rw [integral_add hadd hsum,integral_add h0 h1,integral_const_mul,
    integral_prod _ hg.1,integral_finsetSum S h2]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have := (h.1.2.2.1 i (hS hi)).1.1
  exact (integral_prod _ (hg.2 i hi)).symm

private def rate (G : Game) (d : Field) (S : State) (s : ℝ) (a : ℝ → ℝ) (u : ℝ) :=
  s * density G S s u * (a (s*(1-u)) +
    (G.ν.real univ + S.card/(s*(1-u))) * d S (s*(1-u)))

private theorem rate_deriv (G : Game) (hs : s ∈ Ioc (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1)
    (ha : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (d S) (a t) t) :
    HasDerivAt (fun u => -(density G S s u * d S (s*(1-u)))) (rate G d S s a u) u := by
  have hx := hasDerivAt_id' u
  have hc := (hx.const_sub 1).const_mul s
  have hd := (ha _ (remaining_mem hs hu)).comp u hc
  have hw := ((hx.const_sub 1).fun_pow S.card).fun_mul
    (hx.const_mul (-(s*G.ν.real univ))).exp
  refine (hw.fun_mul hd).fun_neg.congr_deriv ?_
  simp only [Function.comp_apply,density,rate]
  have hv := (sub_pos.mpr hu.2).ne'
  have hs0 := hs.1.ne'
  by_cases hn : S.card = 0
  · simp [hn]; ring
  · rw [← pow_sub_one_mul hn (1-u)]
    field_simp
    ring

private theorem rate_le (G : Game) (hs : s ∈ Ioc (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1)
    (hb : ∀ t ∈ Ioo (0:ℝ) 1, a t + (G.ν.real univ + S.card/t)*d S t ≤
      f S t + (∫ x, if x ≤ p S t then d S t else 0 ∂G.ν) +
      ∑ i ∈ S, (∫ x, if x ≤ p (S.erase i) t then d (S.erase i) t else 0 ∂G.law i)/t) :
    rate G d S s a u ≤ rhs G p f d S s u := by
  have hc : 0 ≤ density G S s u :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr hu.2.le) _) (exp_pos _).le
  refine (mul_le_mul_of_nonneg_left (hb _ (remaining_mem hs hu)) (mul_nonneg hs.1.le hc)).trans_eq ?_
  unfold rhs jump
  dsimp only
  rw [mul_add,mul_add,integral_smul_measure, ENNReal.toReal_ofReal hs.1.le, smul_eq_mul,
    integral_const_mul, mul_assoc, mul_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hn := (Finset.card_pos.mpr ⟨i,hi⟩).ne'
  rw [integral_const_mul,density,density,Finset.card_erase_of_mem hi,← pow_sub_one_mul hn (1-u)]
  have hv := (sub_pos.mpr hu.2).ne'
  have hs0 := hs.1.ne'
  field_simp

theorem step_bound (h : regular G B) (hS : (S : Set ℕ) ⊆ G.active) (hs : s ∈ Ioc (0:ℝ) 1)
    (hp : ∀ T, Measurable (p T)) (hf : ∀ T, ContinuousOn (f T) (Icc 0 1))
    (hd : ∀ T, ContinuousOn (d T) (Icc 0 1)) (hd0 : d S 0 = 0)
    (ha : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (d S) (a t) t)
    (hu : ∀ t ∈ Ioo (0:ℝ) 1, a t + (G.ν.real univ + S.card/t)*d S t ≤
      f S t + (∫ x, if x ≤ p S t then d S t else 0 ∂G.ν) +
      ∑ i ∈ S, (∫ x, if x ≤ p (S.erase i) t then d (S.erase i) t else 0 ∂G.law i)/t) :
    Good G p d S s ∧ d S s ≤ step G p f d S s := by
  have hg := good_of_cont h hS hs hp hd
  obtain ⟨hi,he⟩ := rhs_spec h hS hs (hf S) hg
  refine ⟨hg,?_⟩
  have hle := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (g' := rate G d S s a) zero_le_one (weighted_cont G hs (hd S)).neg
    (fun u hu => (rate_deriv G hs hu ha).hasDerivWithinAt) hi (fun u hv => rate_le G hs hv hu)
  rw [he] at hle
  simpa [density,hd0] using hle

end Sharp.PS.Trial
