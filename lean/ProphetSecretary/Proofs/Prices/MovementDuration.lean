module

public import ProphetSecretary.Prices
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Duration of the first-positive rule in a finite game without a stream.
Each label's survival factor lies above the exponential with the same
values at zero and one. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Prices.Movement

def surv (G : Game) (S : Finset ℕ) (u : ℝ) :=
  ∏ j ∈ S, (1-u*success G j)

def duration (G : Game) (S : Finset ℕ) := ∫ u in (0:ℝ)..1, surv G S u

variable {G : Game} {i : ℕ} {S : Finset ℕ}

theorem continuous_surv (G : Game) (S : Finset ℕ) : Continuous (surv G S) := by
  unfold surv
  fun_prop

theorem surv_mem (hl : ∀ j ∈ G.active, success G j < 1)
    (hS : (S : Set ℕ) ⊆ G.active) {u : ℝ} (hu : u ∈ Icc 0 1) :
    surv G S u ∈ Icc 0 1 := by
  have hn (j : ℕ) (hj : j ∈ S) : 0 ≤ 1-u*success G j :=
    sub_nonneg.mpr ((mul_le_of_le_one_left measureReal_nonneg hu.2).trans (hl j (hS hj)).le)
  refine ⟨Finset.prod_nonneg hn,?_⟩
  simpa only [surv,Finset.prod_const_one] using Finset.prod_le_prod₀ hn
    (g:=fun _ => (1:ℝ)) (fun _ _ => sub_le_self _ (mul_nonneg hu.1 measureReal_nonneg))

theorem duration_mem (hl : ∀ j ∈ G.active, success G j < 1)
    (hS : (S : Set ℕ) ⊆ G.active) : duration G S ∈ Ioc 0 1 := by
  have hc := continuous_surv G S
  refine ⟨intervalIntegral.integral_pos zero_lt_one hc.continuousOn
    (fun _ hu => (surv_mem hl hS (Ioc_subset_Icc_self hu)).1)
    ⟨0,left_mem_Icc.mpr zero_le_one,by simp [surv]⟩,?_⟩
  refine le_trans (intervalIntegral.integral_mono_on zero_le_one
    (hc.intervalIntegrable _ _) intervalIntegrable_const
    (fun u hu => (surv_mem hl hS hu).2)) ?_
  simp

theorem T₀_pos (x : ℝ) : 0 < T₀ x :=
  intervalIntegral.integral_pos zero_lt_one (by fun_prop)
    (fun _ _ => (exp_pos _).le) ⟨0,left_mem_Icc.mpr zero_le_one,exp_pos _⟩

private theorem factor {p u : ℝ} (hp : p < 1) (hu : u ∈ Icc 0 1) :
    exp (log (1-p)*u) ≤ 1-u*p := by
  have h := convexOn_exp.2 (mem_univ (log (1-p))) (mem_univ (0:ℝ))
    hu.1 (sub_nonneg.mpr hu.2) (add_sub_cancel ..)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,exp_zero,
    exp_log (sub_pos.mpr hp),mul_comm u (log (1-p))] at h
  exact h.trans_eq (by ring)

theorem T₀_le_duration (hfin : G.active.Finite) (hl : ∀ j ∈ G.active, success G j < 1)
    (hS : (S : Set ℕ) ⊆ G.active) (hi : i ∈ G.active) (hnS : i ∉ S) :
    T₀ ((∑' j : G.active, -log (1-success G j)) + log (1-success G i)) ≤ duration G S := by
  let k (j : ℕ) := -log (1-success G j)
  have he : (∑' j : G.active, k j) = ∑ j ∈ hfin.toFinset, k j := by
    rw [tsum_subtype G.active k,tsum_eq_sum (s:=hfin.toFinset)]
    · exact Finset.sum_congr rfl fun j hj => indicator_of_mem (hfin.mem_toFinset.mp hj) _
    · exact fun j hj => indicator_of_notMem (mt hfin.mem_toFinset.mpr hj) _
  have hs : insert i S ⊆ hfin.toFinset := by
    intro j hj
    exact hfin.mem_toFinset.mpr ((Finset.mem_insert.mp hj).elim
      (fun e => e.symm ▸ hi) (fun h => hS h))
  have hk : ∑ j ∈ insert i S, k j ≤ ∑ j ∈ hfin.toFinset, k j := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hs fun j hj _ => ?_
    exact neg_nonneg.mpr (log_nonpos (sub_pos.mpr (hl j (hfin.mem_toFinset.mp hj))).le
      (sub_le_self _ measureReal_nonneg))
  rw [Finset.sum_insert hnS,← he] at hk
  have hr : -((∑' j : G.active, k j)+log (1-success G i)) ≤ ∑ j ∈ S, log (1-success G j) := by
    rw [show k i = -log (1-success G i) from rfl,
      show (∑ j ∈ S, k j) = -(∑ j ∈ S, log (1-success G j)) from Finset.sum_neg_distrib (fun j => log (1-success G j))] at hk
    linarith only [hk]
  unfold T₀ duration
  refine intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    ((continuous_surv G S).intervalIntegrable _ _) ?_
  intro u hu
  refine le_trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr hu.1)) ?_
  rw [Finset.sum_mul,Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le)
    (fun j hj => factor (hl j (hS hj)) hu)

end Sharp.Prices.Movement
