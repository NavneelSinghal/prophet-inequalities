module

public import ProphetSecretary.Proofs.Games.TrialRestoreCompare
public import ProphetSecretary.Proofs.Games.TrialRestoreShift
public import ProphetSecretary.Proofs.Games.TrialRestoreSum
public import ProphetSecretary.Proofs.Games.TrialRestoreExpiry
public import ProphetSecretary.Proofs.Games.TrialRestoreLimit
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
variable {G R F : Game} {σ : ℕ → Law} {B z s : ℝ} {S A : State}

/-! lift.tex:134–231. The finite recurrence compares restored and
shifted values after every observation, using the shifted old rule
to determine which offers are reached. We integrate the resulting
difference of conditional payoffs with the first-arrival density.
This implements the paper's telescoping argument. To include a terminal
payment in the same recurrence, first pay z with density (n+1)t^n
while the game is still running. In the limit this pays z on expiry. -/

theorem initial (h : Data G R F σ B z) (n : ℕ) (hA : ↑A = F.active) :
    total R F σ A z n A 1 =
      R.V + z - F.V + (pay R R F 0 (gain (σ 0)) +
      ∑ i ∈ A, pay R R F (i+1) (gain (σ (i+1)))) := by
  have ha := hA.trans h.same
  have he (H : Game) (hh : ↑A = H.active) : continuation H A 1 = H.V := by
    simp [continuation,Game.v,Game.subset,hh]
  have h0 : ↑A = (R.without 0).active := by simp [Game.without,ha]
  have hv (j : ℕ) (hj : j ∈ F.indices) (S : State) (hs : ↑S = (R.without j).active) :
      value R (price R j) (reward F σ j) S 1 = pay R R F j (gain (σ j)) := by
    have := h.fin _ hj
    exact value_eq_pay h.shifted h.shifted h.full rfl h.same hs (gain_cont _ (h.int _ hj))
  have hl (i : ℕ) (hi : i ∈ A) :
      label R i (reward F σ (i+1)) A 1 = pay R R F (i+1) (gain (σ (i+1))) := by
    rw [label,ite_eq_left hi,div_one]
    apply hv _ (Or.inr ⟨i,hA.subset hi,rfl⟩)
    ext j
    simp [Game.without,← ha,and_comm]
  simp only [total,Pi.add_apply,Finset.sum_apply,Finset.sum_congr rfl hl]
  rw [hv 0 (mem_insert _ _) A h0,diffV,he R ha,he F hA]
  simp [bonus,add_assoc]

theorem paid_comparison (h : G.restores F σ) (hr : R.finiteUnit) (d : Data G R F σ B z)
    (hA : ↑A = F.active) :
    R.V + z - F.V + R.expiryProb * F.Tadd σ ≤ z * R.expiryProb := by
  refine ge_of_tendsto (expiry_limit hr d.pos (hA.trans d.same)) ?_
  refine Filter.Eventually.of_forall fun n => ?_
  have hw := compare_total d n hA.subset
  rw [initial d n hA] at hw
  exact (add_le_add le_rfl (pay_sum h hr d.same.symm hA)).trans hw

theorem finite (G F : Game) (σ : ℕ → Law) (h : G.restores F σ) (hf : G.active.Finite) :
    c * (1 + ∫ ω, G.M ω ∂G.sample) + (1-c)*F.Tadd σ ≤ F.V := by
  have hz : 0 ≤ F.Tadd σ := by
    unfold Game.Tadd Game.trialSum
    refine tsum_nonneg fun j => integral_nonneg fun x => ?_
    exact intervalIntegral.integral_nonneg zero_le_one fun _ _ =>
      integral_nonneg fun _ => le_max_right _ _
  obtain ⟨R,hr,ha,hp,he⟩ := shifted h.1 hf hz
  obtain ⟨B,d⟩ := data_of h hr ha hz he (fun j hj => sigma_int h hj)
  have hc : 0 ≤ c := le_trans (by norm_num : (0:ℝ) ≤ 1/2) first_bound.1
  have hu := (mul_le_mul_of_nonneg_left hp hc).trans (universal R hr.1)
  have hw := paid_comparison h hr d (hf.coe_toFinset.trans h.2.2.1.symm)
  rw [Game.P,h.1.2.1] at hu
  linarith only [hu,hw]

end Sharp.PS.Restore

namespace Sharp.PS

theorem restore_verified (G F : Game) (σ : ℕ → Law) (h : G.restores F σ) :
    c * (1 + ∫ ω, G.M ω ∂G.sample) + (1-c)*F.Tadd σ ≤ F.V :=
  Trial.restore_of_finite Restore.finite G F σ h

end Sharp.PS
