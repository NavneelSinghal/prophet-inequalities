module

import all ProphetSecretary.Proofs.Games.TrialODE

public import ProphetSecretary.Proofs.Games.TrialRestoreKernel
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

/-! Each pending label arrives at rate 1/s. The survival density
contains one factor of s for that label. They cancel in the time
integral, including at the terminal endpoint. -/

variable {i : ℕ} {a : ℝ → ℝ} {g : ℕ → Trial.Field}

def rateFees (f : Trial.Field) (g : ℕ → Trial.Field) : Trial.Field :=
  fun S t => f S t - ∑ i ∈ S, g i (S.erase i) t / t

def Weighted (R : Game) (S : State) (s : ℝ) (f : Trial.Field) (t : ℝ) :=
  density R S s t * f S (s*(1-t))

theorem fee_identity (hs : s ∈ Ioc 0 1) (ht : t ∈ Ioo (0:ℝ) 1) (hi : i ∈ S) :
    s * (density R S s t * (g i (S.erase i) (s*(1-t)) / (s*(1-t)))) =
      Weighted R (S.erase i) s (g i) t := by
  have hn := (Finset.card_pos.mpr ⟨i,hi⟩).ne'
  rw [Weighted,density,density,Finset.card_erase_of_mem hi,← pow_sub_one_mul hn (1-t)]
  have hs0 := hs.1.ne'
  have ht0 := (sub_pos.mpr ht.2).ne'
  field_simp

private theorem rhs_label (hs : s ∈ Ioc 0 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    Trial.rhs R p (rateFees f g) d S s t =
      Trial.rhs R p f d S s t - ∑ i ∈ S, Weighted R (S.erase i) s (g i) t := by
  simp only [Trial.rhs,rateFees,mul_sub,Finset.mul_sum]
  rw [← mul_sub s 1 t,Finset.sum_congr rfl (fun i hi => fee_identity (S:=S) (R:=R) (g:=g) hs ht hi)]
  ring

theorem rate_bound (h : regular R B) (hS : ↑S ⊆ R.active) (hs : s ∈ Ioc 0 1)
    (hp : ∀ T, Measurable (p T)) (hf : ContinuousOn (f S) (Icc 0 1))
    (hg : ∀ i ∈ S, ContinuousOn (g i (S.erase i)) (Icc 0 1))
    (hd : ∀ T, ContinuousOn (d T) (Icc 0 1)) (hd0 : S = ∅ → d S 0 = 0)
    (ha : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (d S) (a t) t)
    (hu : ∀ t ∈ Ioo (0:ℝ) 1, a t + (R.ν.real univ + S.card/t)*d S t ≤
      rateFees f g S t + (∫ x, if x ≤ p S t then d S t else 0 ∂R.ν) +
      ∑ i ∈ S, (∫ x, if x ≤ p (S.erase i) t then d (S.erase i) t else 0 ∂R.law i)/t) :
    Bound R p d S s (sourceTerm R f S s - ∑ i ∈ S, due R i (g i) S s) := by
  have hj := good_of_cont h hS hs hp hd
  obtain ⟨hi,he⟩ := Trial.rhs_spec h hS hs hf hj
  let W := fun i => Weighted R (S.erase i) s (g i)
  have hw (i : ℕ) (hi : i ∈ S) : IntegrableOn (W i) (Ioc 0 1) :=
    Trial.weighted_int R hs (hg i hi)
  have hh (i : ℕ) (hi : i ∈ S) :
      (∫ t in Ioc (0:ℝ) 1, W i t) = due R i (g i) S s := by
    rw [due,ite_eq_left hi,sourceTerm,mul_div_cancel_left₀ _ hs.1.ne']
    rfl
  have hi' : IntegrableOn (fun t => ∑ i ∈ S, W i t) (Ioc 0 1) :=
    integrable_finsetSum S hw
  have hsub : IntegrableOn (fun t => Trial.rhs R p f d S s t - ∑ i ∈ S, W i t) (Icc 0 1) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (hi.mono_set Ioc_subset_Icc_self).sub hi'
  have hle := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (g' := Trial.rate R d S s a) zero_le_one (Trial.weighted_cont R hs (hd S)).neg
    (fun u hu => (Trial.rate_deriv R hs hu ha).hasDerivWithinAt) hsub
    (fun u hv => (Trial.rate_le R hs hv hu).trans_eq (rhs_label hs hv))
  rw [intervalIntegral.integral_of_le zero_le_one,
    integral_sub (hi.mono_set Ioc_subset_Icc_self) hi',integral_finsetSum S hw,
    Finset.sum_congr rfl hh,← intervalIntegral.integral_of_le zero_le_one,he,
    step_zero] at hle
  have hz : density R S s 1 * d S (s*(1-1)) = 0 := by
    by_cases hn : S = ∅
    · simp [hd0 hn]
    · simp [density,hn]
  simp only [Pi.neg_apply] at hle
  rw [hz] at hle
  have hz' : density R S s 0 = 1 := by simp [density]
  simp only [hz',neg_zero,sub_zero,mul_one,one_mul,sub_neg_eq_add,zero_add] at hle
  exact ⟨hj,hle.trans_eq (by ring)⟩

end Sharp.PS.Restore
