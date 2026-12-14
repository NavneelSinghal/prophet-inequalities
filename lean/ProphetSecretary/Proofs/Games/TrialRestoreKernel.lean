module

import all ProphetSecretary.Proofs.Games.TrialODE

public import ProphetSecretary.Proofs.Games.TrialDerivative
public import ProphetSecretary.Proofs.Games.TrialSurvival
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Sharp.Cloud Topology
namespace Sharp.PS.Restore
open Trial Flow
open scoped Classical
variable {p d e f : Trial.Field} {k l : ℝ}
variable {G R F : Game} {σ : ℕ → Law} {B z s : ℝ} {S A : State}

/-! The continuation terms after an observation are linear in the
payoff being compared when the old threshold rule is fixed. Here the
one-step inequalities carry the source terms separately, so we can
add a term for each restored source. -/

def Bound (R : Game) (p d : Trial.Field) (S : State) (s k : ℝ) :=
  Good R p d S s ∧ d S s ≤ k + step R p 0 d S s

theorem step_zero (R : Game) (p f d : Trial.Field) (S : State) (s : ℝ) :
    step R p f d S s = sourceTerm R f S s + step R p 0 d S s := by
  simp only [step,sourceTerm,Pi.zero_apply,mul_zero,integral_zero,zero_add,add_assoc]

theorem jump_add (R : Game) (p d e : Trial.Field) (S : State) (s : ℝ) :
    jump R p (d+e) S s = jump R p d S s + jump R p e S s := by
  funext x
  simp only [jump,Pi.add_apply]
  split <;> ring

theorem Bound.add (hd : Bound R p d S s k) (he : Bound R p e S s l) :
    Bound R p (d+e) S s (k+l) := by
  have ha (T : State) := jump_add R p d e T s
  constructor
  · simp only [Good,ha]
    exact ⟨hd.1.1.add he.1.1,fun i hi => (hd.1.2 i hi).add (he.1.2 i hi)⟩
  have hh (i : ℕ) (hi : i ∈ S) := integral_add (hd.1.2 i hi) (he.1.2 i hi)
  refine (add_le_add hd.2 he.2).trans_eq ?_
  simp only [step,ha]
  simp only [Pi.add_apply,integral_add hd.1.1 he.1.1]
  rw [Finset.sum_congr rfl hh,Finset.sum_add_distrib]
  simp only [sourceTerm,Pi.zero_apply,mul_zero,integral_zero]
  ring

theorem Bound.sum (A : State) (d : ℕ → Trial.Field) (k : ℕ → ℝ)
    (h : ∀ i ∈ A, Bound R p (d i) S s (k i)) :
    Bound R p (∑ i ∈ A, d i) S s (∑ i ∈ A, k i) := by
  induction A using Finset.induction_on with
  | empty =>
    simp [Bound,Good,jump,step,sourceTerm]
    unfold jump
    simp
  | @insert a A ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable {i : ℕ}

def label (R : Game) (i : ℕ) (f : Trial.Field) : Trial.Field :=
  fun S s => if i ∈ S then value R (price R (i+1)) f (S.erase i) s / s else 0

def due (R : Game) (i : ℕ) (f : Trial.Field) (S : State) (s : ℝ) :=
  if i ∈ S then sourceTerm R f (S.erase i) s / s else 0

theorem label_miss (hi : i ∉ S) :
    Bound R (price R 0) (label R i f) S s (due R i f S s) := by
  have hne (j : ℕ) : i ∉ S.erase j := fun hm => hi (Finset.erase_subset _ _ hm)
  simp [Bound,Good,jump,step,sourceTerm,label,due,hi,hne]
  unfold jump
  simp [label,hi,hne]

theorem jump_label (hi : i ∈ S) (hs : s ∈ Ioc 0 1) (μ : Law) [IsFiniteMeasure μ] :
    jump R (price R 0) (label R i f) S s =ᵐ[uniform.prod μ]
      (fun z => jump R (price R (i+1)) (value R (price R (i+1)) f) (S.erase i) s z / s) := by
  have hu : ∀ᵐ t ∂uniform, t ∈ Ioo (0:ℝ) 1 := by
    rw [uniform,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu] with z hz
  have hp : price R (i+1) (S.erase i) = price R 0 S := by
    funext x
    simp [price,plus,Finset.insert_erase hi]
  have hn := (Finset.card_pos.mpr ⟨i,hi⟩).ne'
  simp only [jump,hp,label,ite_eq_left hi,density,Finset.card_erase_of_mem hi]
  rw [← pow_sub_one_mul hn (1-z.1)]
  have hu' := (sub_pos.mpr hz.2).ne'
  have hs' := hs.1.ne'
  split
  · field_simp
  · ring


theorem label_bound (h : regular R B) (hS : ↑S ⊆ R.active) (hs : s ∈ Ioc 0 1)
    (hf : ∀ T, Measurable (f T)) {K : ℝ} (hk : ∀ T, ∀ t ∈ Icc (0:ℝ) 1, |f T t| ≤ K) :
    Bound R (price R 0) (label R i f) S s (due R i f S s) := by
  by_cases hi : i ∈ S
  · have hs' : ↑(S.erase i) ⊆ R.active := fun _ hx => hS (Finset.erase_subset _ _ hx)
    have hv := step_eq h hs' hs (fun T => (continuous_price h (i+1) T).measurable) hf hk
    have : IsFiniteMeasure (ENNReal.ofReal s • R.ν) :=
      ⟨(h.2.2.2.smul ENNReal.ofReal_lt_top).1⟩
    let V := value R (price R (i+1)) f
    have hj0 := jump_label (R := R) (f := f) hi hs (ENNReal.ofReal s • R.ν)
    have he (j : ℕ) (hj : j ∈ S.erase i) :
        jump R (price R 0) (label R i f) (S.erase j) s =ᵐ[uniform.prod (R.law j)]
        (fun z => jump R (price R (i+1)) V ((S.erase i).erase j) s z / s) := by
      obtain ⟨hj',hjS⟩ := Finset.mem_erase.mp hj
      have := (h.1.2.2.1 j (hS hjS)).1.1
      rw [Finset.erase_right_comm]
      exact jump_label (Finset.mem_erase.mpr ⟨Ne.symm hj',hi⟩) hs _
    have hz : jump R (price R 0) (label R i f) (S.erase i) s = fun _ => 0 := by
      funext x
      simp [jump,label]
    constructor
    · refine ⟨(hv.1.1.div_const s).congr hj0.symm,fun j hj => ?_⟩
      by_cases heq : j = i
      · rw [heq,hz]
        exact integrable_zero _ _ _
      have hj' := Finset.mem_erase.mpr ⟨heq,hj⟩
      exact ((hv.1.2 j hj').div_const s).congr (he j hj').symm
    have he' (j : ℕ) (hj : j ∈ S.erase i) := integral_congr_ae (he j hj)
    rw [due,ite_eq_left hi,label,ite_eq_left hi,hv.2.2]
    simp only [step,sourceTerm,Pi.zero_apply,mul_zero,integral_zero,zero_add]
    rw [integral_congr_ae hj0,← Finset.sum_erase_add _ _ hi,hz,integral_zero,add_zero,
      Finset.sum_congr rfl he']
    simp only [integral_div,add_div,Finset.sum_div,V,add_assoc]
    exact le_rfl
  · exact label_miss hi

theorem label_le (h : regular R B) (hs : s ∈ Ioc 0 1)
    {K : ℝ} (hK : 0 ≤ K)
    (hk : ∀ T, ∀ t ∈ Icc (0:ℝ) 1, |f T t| ≤ K) :
    |label R i f S s| ≤ K := by
  unfold label
  split
  next hi =>
    rw [value,mul_div_cancel_left₀ _ hs.1.ne',← Real.norm_eq_abs]
    have h' := regular_subset h (S.erase i) hs
    have := Next.law_prob h'.1 h'.2.2.2.1
    unfold expTest
    refine (norm_integral_le_of_norm_le_const (C:=K) ?_).trans (by rw [probReal_univ,mul_one])
    exact .of_forall fun _ => (Real.norm_eq_abs _).le.trans (test_bound _ _ hs hk _)
  next => simpa

