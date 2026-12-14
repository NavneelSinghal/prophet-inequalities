module

public import ProphetSecretary.Proofs.Prices.MovementFirst
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The survival-weighted comparison in ran.tex:611–628.
Integrate first over the real winning clock, then over the extra
clock. At a real winning time u, the extra label has arrived earlier
with probability u. Thus its success removes the first moment of
each survival factor, multiplied by its own success probability.
This reverses the paper's order of conditioning in the same experiment.
The integral of u Π(u) is at least half the square of the integral of
Π, by replacing u with ∫₀ᵘ Π. Omitting a label can only increase
that integral, giving the common factor T_S/2 in ran.tex:626. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Prices.Movement
open PS PS.Flow Game

variable {G : Game} {i : ℕ} {S R : Finset ℕ} {s : ℝ}

theorem moment_lower (hl : ∀ j ∈ G.active, success G j < 1)
    (hS : (S : Set ℕ) ⊆ G.active) :
    duration G S ^ 2 / 2 ≤ ∫ u in (0:ℝ)..1, u * surv G S u := by
  let f (u : ℝ) := ∫ v in (0:ℝ)..u, surv G S v
  have hc := continuous_surv G S
  have hd (u : ℝ) : HasDerivAt f (surv G S u) u :=
    (hc.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
  have he (u : ℝ) : HasDerivAt (fun v => f v ^ 2 / 2) (f u*surv G S u) u := by
    refine (((hd u).fun_pow 2).div_const 2).congr_deriv ?_
    norm_num
    ring
  have hI := (hf.mul hc).intervalIntegrable (μ := volume) 0 1
  calc
    _ = ∫ u in (0:ℝ)..1, f u * surv G S u := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => he u) hI]
      simp [f,duration]
    _ ≤ _ := by
      refine intervalIntegral.integral_mono_on zero_le_one hI
        ((continuous_id.mul hc).intervalIntegrable _ _) ?_
      intro u hu
      have hh := intervalIntegral.integral_mono_on hu.1
        (hc.intervalIntegrable (μ := volume) _ _) intervalIntegrable_const
        (fun v hv => (surv_mem hl hS ⟨hv.1,hv.2.trans hu.2⟩).2)
      exact mul_le_mul_of_nonneg_right (show f u ≤ u by simpa [f] using hh)
        (surv_mem hl hS hu).1

theorem duration_anti (hl : ∀ j ∈ G.active, success G j < 1)
    (hS : (S : Set ℕ) ⊆ G.active) (hR : R ⊆ S) : duration G S ≤ duration G R := by
  apply intervalIntegral.integral_mono_on zero_le_one
    ((continuous_surv G S).intervalIntegrable _ _) ((continuous_surv G R).intervalIntegrable _ _)
  intro u hu
  exact Finset.prod_le_prod_of_subset_of_le_one₀ hR
    (fun j hj => sub_nonneg.mpr ((mul_le_of_le_one_left measureReal_nonneg hu.2).trans
      (hl j (hS hj)).le))
    (fun _ _ _ => sub_le_self _ (mul_nonneg hu.1 measureReal_nonneg))

theorem duration_insert (hl : ∀ j ∈ G.active, success G j < 1)
    (hS : (S : Set ℕ) ⊆ G.active) (hR : R ⊆ S) (hnS : i ∉ S) :
    duration G (insert i R) ≤ (1-success G i*duration G S/2)*duration G R := by
  have hR' : (R : Set ℕ) ⊆ G.active := fun _ hj => hS (hR hj)
  have hc := continuous_surv G R
  have hp : 0 ≤ success G i := measureReal_nonneg
  have hh : duration G (insert i R) =
      duration G R - success G i * (∫ u in (0:ℝ)..1, u*surv G R u) := by
    unfold duration
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub
      (hc.intervalIntegrable _ _) (g := fun x => success G i * (x * surv G R x))
      (((continuous_id.mul hc).intervalIntegrable _ _).const_mul _)]
    apply intervalIntegral.integral_congr
    intro u _
    unfold surv
    rw [Finset.prod_insert (fun h => hnS (hR h))]
    ring
  have h₀ := mul_le_mul_of_nonneg_right (duration_anti hl hS hR) (duration_mem hl hR').1.le
  have h₁ := mul_le_mul_of_nonneg_left (moment_lower hl hR') hp
  linarith only [hh,h₁,mul_le_mul_of_nonneg_left h₀ hp]

theorem firstValue_insert (h : G.finiteUnit) (hl : ∀ j ∈ G.active, success G j < 1)
    (hS : (S : Set ℕ) ⊆ G.active) (hnS : i ∉ S) (hs : 0 ≤ s) :
    firstValue G (insert i S) s - firstValue G S s ≤
      duration G S * (mean G i - success G i*firstValue G S s/2) := by
  obtain ⟨B,hB⟩ := h.1.1
  let f := 1-success G i*duration G S/2
  have h₀ := mul_le_mul_of_nonneg_left (duration_insert hl hS le_rfl hnS) hs
  have h₁ : (∑ j ∈ S, mean G j * duration G ((insert i S).erase j)) ≤
      ∑ j ∈ S, f*(mean G j * duration G (S.erase j)) := by
    apply Finset.sum_le_sum
    intro j hj
    have hij : i ≠ j := by rintro rfl; exact hnS hj
    rw [Finset.erase_insert_of_ne hij, mul_left_comm f]
    exact mul_le_mul_of_nonneg_left (duration_insert hl hS (Finset.erase_subset _ _) hnS)
      (mean_nonneg (hB.2.2.1 j (hS hj)).1)
  rw [← Finset.mul_sum] at h₁
  unfold f at h₁
  unfold firstValue
  rw [Finset.sum_insert hnS, Finset.erase_insert hnS]
  linarith only [h₀,h₁]

end Sharp.Prices.Movement
