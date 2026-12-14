module

public import ProphetSecretary.Proofs.Fixed.CopyFTC
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.Copy
open Loss
variable {F : Reduction} {φ : Fn} {z t : ℝ}

/-! Before seeing d the rule uses its pending price. Choosing the fictitious
remaining time −1 keeps this price in force for the whole interval. -/

theorem pending_price (F : Reduction) (ht : t ∈ unit) :
    F.plan.W (-1) t = F.plan.U (1-t) :=
  ite_eq_left (show t < 1 - -1 by linarith [ht.2])

theorem pending_int (h : F.base) (hr : Regular F) (hp : Prices F φ) :
    IntervalIntegrable (cost F φ (-1)) volume 0 1 := by
  let p (t : ℝ) := t + (F.d + F.G * F.plan.U (1-t))
  have hc : ContinuousOn p (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_id.add
      (continuousOn_const.add (continuousOn_const.mul (flip_cont hp.pending_cont)))
  have hb : ContinuousOn (rate F φ F.plan.U) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact rate_cont hp hp.pending_cont
  have ha := ((hazard_int h hr (-1)).mul_continuousOn hc).add
    (((survive_ac h hr (-1)).continuousOn.mul hb).intervalIntegrable)
  refine IntervalIntegrable.congr ?_ ha
  rw [uIoc_of_le zero_le_one]
  intro t ht
  simp only [p,cost,Pi.mul_apply,rate,Reduction.threshold,pending_price F (Ioc_subset_Icc_self ht)]

theorem survive_zero (F : Reduction) (z : ℝ) : F.survive F.labels z 0 = 1 := by
  simp [Reduction.survive,Reduction.qualifies]

def clockCost (F : Reduction) (φ : Fn) (t : ℝ) :=
  (∫ u in (0:ℝ)..t, cost F φ (-1) u) + F.survive F.labels (-1) t * atClock F t

/-- The factor 1−t is the probability that d is still pending. Its derivative
accounts for the jump to the better of d and the spent continuation price. -/
theorem clock_total (h : F.base) (hr : Regular F) (hp : Prices F φ) :
    IntervalIntegrable (clockCost F φ) volume 0 1 ∧
    (∫ t in (0:ℝ)..1, clockCost F φ t) = F.d + F.G * F.plan.U 1 := by
  have hc : AbsolutelyContinuousOnInterval (fun t => 1-t) 0 1 :=
    ac_of_deriv (continuousOn_const.sub continuousOn_id)
      (continuousOn_const (c := (-1:ℝ))) (fun _ _ => (hasDerivAt_id' _).const_sub _)
  have hi := pending_int h hr hp
  have ha := (hc.fun_mul (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).fun_add
    ((survive_ac h hr (-1)).fun_mul (weighted_ac hp))
  have hd : ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 →
      HasDerivAt (fun t => (1-t) * (∫ u in (0:ℝ)..t, cost F φ (-1) u) +
        F.survive F.labels (-1) t * weighted F t) (-clockCost F φ t) t := by
    filter_upwards [survive_deriv h hr (-1),IntervalIntegrable.ae_hasDerivAt_integral hi]
      with t ht ht' hu
    have hu' := Ioo_subset_Icc_self hu
    have hb := ht' (by rwa [uIcc_of_le zero_le_one]) 0 left_mem_uIcc
    apply ((((hasDerivAt_id' t).const_sub 1).fun_mul hb).fun_add
      ((ht hu').fun_mul (weighted_deriv hp hu))).congr_deriv
    unfold clockCost
    simp only [weighted,rate,cost,Reduction.threshold,pending_price F hu']
    ring
  simpa only [weighted,sub_zero,zero_add,survive_zero,sub_self,one_mul,mul_zero,
    zero_mul,add_zero,intervalIntegral.integral_same] using ac_eval ⟨le_rfl,zero_le_one⟩ ha hd

end Sharp.Fixed.Copy
