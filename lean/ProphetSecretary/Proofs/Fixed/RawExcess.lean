module

public import ProphetSecretary.Proofs.Fixed.RawExcessTail
public import ProphetSecretary.Proofs.Fixed.RawChord
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The second bound in fix:Bcap, fix.tex 953–958. Omitting label i
removes its factor 1/(1-pᵢ) at z=1. The factor 1-pᵢ cancels the
denominator in the odds and leaves the unconditional excess. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Fixed
open Game PS Prices.Area
variable {E : Normal} {S : Set ℕ} {s : ℝ}

private theorem generating_mean (h : E.valid) (hS : S ⊆ E.ordinary.active)
    (hs : s ∈ Ioc (0:ℝ) 1) :
    (∫ z in (0:ℝ)..1, E.generating S s z) ≤ E.generating S s 1 := by
  have hh : S ⊆ E.G.active := fun _ hi => (hS hi).1
  have hl := fun i hi => Cutoff.labels h i (hS hi)
  have he := intervalIntegral.integral_mono_on zero_le_one
    (First.generating_integrable (Cutoff.unit h) hh hs hl) intervalIntegrable_const
    (fun z hz => (First.generating_bounds (Cutoff.unit h) hh hs hl hz).2)
  simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using he

private theorem omit_bound (h : E.valid) (hS : S ⊆ E.ordinary.active)
    (hs : s ∈ Ioc (0:ℝ) 1) (i : S) :
    (∫ z in (0:ℝ)..1, E.generating (S \ {i.val}) s z) ≤ exp E.rate*(1-E.pᵢ i) := by
  have hp := sub_pos.mpr (Cutoff.labels h i (hS i.property)).1
  have ht := First.generating_omit (Cutoff.unit h) (S := S) (fun _ hi => (hS hi).1)
    (fun j hj => Cutoff.labels h j (hS hj)) (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
    i.property s
  refine (generating_mean h (sdiff_subset.trans hS) hs).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right (raw_generating h hS hs) hp.le))
  rw [ht,Normal.odds]
  apply le_of_eq
  field_simp
  ring

theorem second_excess (h : E.valid) (hS : S ⊆ E.ordinary.active) (hs : s ∈ Ioc (0:ℝ) 1) :
    (∫ y, y-E.d ∂E.G.ν)*s*(∫ z in (0:ℝ)..1, E.generating S s z) +
      (∑' i : S, E.odds i*(E.mean i-E.d)*(∫ z in (0:ℝ)..1,
        E.generating (S \ {i.val}) s z)) ≤ exp E.rate*(E.KO - E.d*E.rate) := by
  have hv : 0 ≤ ∫ y, y-E.d ∂E.G.ν :=
    integral_nonneg_of_ae ((Cutoff.marks h).mono fun _ hy => sub_nonneg.mpr hy)
  have hx : (∫ y, y-E.d ∂E.G.ν)*s*(∫ z in (0:ℝ)..1, E.generating S s z) ≤
      exp E.rate * (∫ y, y-E.d ∂E.G.ν) := by
    refine le_trans (mul_le_mul_of_nonneg_left
      ((generating_mean h hS hs).trans (raw_generating h hS hs)) (mul_nonneg hv hs.1.le)) ?_
    rw [mul_comm (exp E.rate)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hv hs.2) (exp_pos _).le
  have ht := First.B_sum (Cutoff.unit h) (S := S) (fun _ hi => (hS hi).1) hs
    (d_pos h).le (fun i hi => Cutoff.labels h i (hS hi))
  refine le_of_tendsto (ht.hasSum.const_add _) (.of_forall fun A => ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (finite_excess h hS A) (exp_pos _).le)
  rw [mul_add,Finset.mul_sum]
  refine add_le_add hx (Finset.sum_le_sum fun i _ => ?_)
  have hc := (First.coeff_bounds (bound h) (hS i.property).1 (d_pos h).le
    (Cutoff.labels h i (hS i.property))).1
  exact (mul_le_mul_of_nonneg_left (omit_bound h hS hs i) hc).trans_eq (mul_left_comm _ _ _)

end Sharp.Fixed
