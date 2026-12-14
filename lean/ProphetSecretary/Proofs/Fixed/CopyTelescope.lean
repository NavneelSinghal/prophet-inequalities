module

public import ProphetSecretary.Proofs.Fixed.CopyPending
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.Copy
open Loss
variable {F : Reduction} {φ : Fn} {z t : ℝ}

theorem survive_before (F : Reduction) (S : Set ℕ) (hz : z ∈ unit) (ht : 0 ≤ t) (htz : t ≤ 1-z) :
    F.survive S z t = F.survive S (-1) t := by
  apply tprod_congr
  intro i
  congr 1
  unfold Reduction.qualifies
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le ht]
  filter_upwards [ignore_one t] with u hu hu'
  have hu₁ := hu'.2.lt_of_ne hu
  simp only [Reduction.threshold,Schedule.W,ite_eq_left (hu₁.trans_le htz)]
  rw [ite_eq_left (show u < 1 - -1 by linarith [hz.1])]

theorem cost_before (F : Reduction) (φ : Fn) (hz : z ∈ unit)
    (ht : t ∈ Ioo (0:ℝ) (1-z)) : cost F φ z t = cost F φ (-1) t := by
  have hu : t ∈ unit := ⟨ht.1.le,ht.2.le.trans (one_sub_mem hz).2⟩
  have hw : F.plan.W z t = F.plan.U (1-t) := ite_eq_left ht.2
  simp only [cost,hazard,Reduction.threshold,hw,pending_price F hu,
    survive_before (z:=z) F _ hz ht.1.le ht.2.le]

theorem spent_total (h : F.base) (hr : Regular F) (hp : Prices F φ)
    (hz : z ∈ Ioo (0:ℝ) 1) :
    IntervalIntegrable (cost F φ z) volume (1-z) 1 ∧
    (∫ t in (1-z)..1, cost F φ z t) =
      F.survive F.labels z (1-z) * spent F (1-z) - F.survive F.labels z 1 := by
  have hu := one_sub_mem (Ioo_subset_Icc_self hz)
  have he : spent F 1 = 1 := by simp [spent,hp.zero]
  have ha := (survive_ac h hr z).fun_mul (spent_ac hp)
  have hd : ∀ᵐ t : ℝ, t ∈ Ioo (1-z) 1 →
      HasDerivAt (fun t => F.survive F.labels z t * spent F t) (-cost F φ z t) t := by
    filter_upwards [survive_deriv h hr z] with t ht ht'
    have hb : t ∈ Ioo (0:ℝ) 1 := ⟨hu.1.trans_lt ht'.1,ht'.2⟩
    apply ((ht (Ioo_subset_Icc_self hb)).fun_mul (spent_deriv hp hb)).congr_deriv
    have hw : F.plan.W z t = F.plan.v (1-t) := ite_eq_right (not_lt.mpr ht'.1.le)
    simp only [rate,spent,cost,Reduction.threshold,hw]
    ring
  simpa only [he,mul_one] using ac_eval hu ha hd

theorem path (h : F.base) (hr : Regular F) (hp : Prices F φ) (hz : z ∈ Ioo (0:ℝ) 1) :
    terminal F z + (∫ t in (0:ℝ)..F.plan.stop z, cost F φ z t) = clockCost F φ (1-z) := by
  have hz' := Ioo_subset_Icc_self hz
  have hu := one_sub_mem hz'
  have he : ∀ᵐ t : ℝ, t ∈ uIoc (0:ℝ) (1-z) → cost F φ z t = cost F φ (-1) t := by
    rw [uIoc_of_le hu.1]
    filter_upwards [ignore_one (1-z)] with t ht ht'
    exact cost_before F φ hz' ⟨ht'.1,ht'.2.lt_of_ne ht⟩
  have hb := intervalIntegral.integral_congr_ae he
  have hs := survive_before F F.labels hz' hu.1 (le_refl (1-z))
  rw [terminal,clockCost,← hs]
  by_cases hc : z ≤ F.a
  · have hv := (hp.cutoff z hz).mpr hc
    have hstop : F.plan.stop z = 1-z := ite_eq_left hc
    rw [hstop,hb,atClock,sub_sub_cancel,pos,max_eq_right hv,mul_zero,add_zero,ite_eq_left hc,
      add_comm]
  have hv := (not_le.mp (mt (hp.cutoff z hz).mp hc)).le
  have hstop : F.plan.stop z = 1 := ite_eq_right hc
  have hi : IntervalIntegrable (cost F φ z) volume 0 (1-z) := by
    refine ((pending_int h hr hp).mono_set ?_).congr_ae ?_
    · rw [uIcc_of_le hu.1,uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl hu.2
    · exact EventuallyEq.symm ((ae_restrict_iff' measurableSet_uIoc).mpr he)
  obtain ⟨hpost,hd⟩ := spent_total h hr hp hz
  rw [hstop,← intervalIntegral.integral_add_adjacent_intervals hi hpost,hb,hd,
    ite_eq_right hc,atClock,spent,sub_sub_cancel,pos,max_eq_left hv]
  ring

theorem telescope (h : F.base) (hr : Regular F) (hp : Prices F φ) :
    (∫ z in (0:ℝ)..1, terminal F z) + F.plan.average (cost F φ) =
      F.d + F.G * F.plan.U 1 := by
  obtain ⟨hi,he⟩ := clock_total h hr hp
  have hi' := hi.symm.comp_sub_left 1
  rw [sub_self,sub_zero] at hi'
  have he' : (∫ z in (0:ℝ)..1, clockCost F φ (1-z)) = F.d + F.G * F.plan.U 1 := by
    rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero,he]
  have ha : F.plan.average (cost F φ) =
      ∫ z in (0:ℝ)..1, clockCost F φ (1-z) - terminal F z := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le zero_le_one]
    filter_upwards [ignore_one 1] with z hz hz'
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (path h hr hp ⟨hz'.1,hz'.2.lt_of_ne hz⟩))
  rw [ha,intervalIntegral.integral_sub hi' (terminal_int h hr),he']
  ring

end Sharp.Fixed.Copy
