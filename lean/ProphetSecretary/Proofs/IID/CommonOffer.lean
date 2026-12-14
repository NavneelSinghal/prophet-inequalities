module

public import ProphetSecretary.Proofs.IID.CommonSchedule
public import ProphetSecretary.Proofs.IID.AdmissionProbability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! iid/lower-bound.tex:110–115. The ordinary cutoff is the same in
both states. The offer is accepted only after the last admission time. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Set
namespace Sharp.IID.Common
open Admission

variable {g l : ℝ} {b : ℝ → ℝ} {I : Ranked}

theorem A_pos (hg : g ∈ Ioo (0:ℝ) 1) (hl : 0 < l) : 0 < A g l :=
  mul_pos (k_pos hg hl.le) (exp_pos _)

theorem h_le (hg : g ∈ Ioo (0:ℝ) 1) (hl : 0 < l) : h g l ≤ 1 := by
  have := A_pos hg hl
  have := hg.1
  exact sub_le_self _ (div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) hl.le)

namespace Cut
variable (hb : Cut g l b)
include hb

theorem valid (hg : g ∈ Ioo (0:ℝ) 1) (hl : 0 < l) (ht : θ g l ≤ h g l)
    (hi : l ≤ I.rate) : (rule g l b).Valid I.rate := by
  have hm (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) : b t ∈ Icc 0 I.rate :=
    ⟨(hb.mem t).1, (hb.mem t).2.trans hi⟩
  exact ⟨⟨(θ_nn hg hl.le).trans ht, h_le hg hl⟩, hb.cont.measurable,
    hb.cont.measurable, hm, hm⟩

theorem survive (s t : ℝ) : (rule g l b).survive s t = (rule g l b).Φ t := by
  change exp (-(∫ x in (0:ℝ)..s, b x)) * exp (-(∫ x in s..t, b x)) =
    exp (-(∫ x in (0:ℝ)..t, b x))
  rw [← exp_add, ← neg_add, intervalIntegral.integral_add_adjacent_intervals
    (hb.cont.intervalIntegrable _ _) (hb.cont.intervalIntegrable _ _)]

theorem rejected (t : ℝ) :
    (rule g l b).rejected t = min t (h g l) * (rule g l b).Φ t := by
  simp only [Admission.Rule.rejected, hb.survive, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]
  rfl

theorem Φ_late (hg : g ∈ Ioo (0:ℝ) 1) (hl : 0 < l) {t : ℝ} (ht : θ g l ≤ t) :
    (rule g l b).Φ t = A g l * exp (l*(1-t)) := by
  have hc : (∫ x in θ g l..t, b x) = (t-θ g l) * l := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    intro x hx
    exact le_antisymm (hb.mem x).2 ((hb.admit x ((θ_nn hg hl.le).trans hx.1) l
      ⟨hl.le,le_rfl⟩).mpr hx.1)
  rw [← hb.survive (θ g l), Admission.Rule.survive, hb.Φθ hg ⟨hl.le,le_rfl⟩]
  change k g l * exp (-(∫ x in θ g l..t, b x)) = _
  rw [hc, A, mul_assoc, ← exp_add]
  ring_nf

theorem miss (hg : g ∈ Ioo (0:ℝ) 1) (hl : 0 < l) (ht : θ g l ≤ h g l)
    (hi : l ≤ I.rate) : I.miss (rule g l b).policy = h g l * A g l := by
  have hu := h_le hg hl
  rw [Admission.Rule.miss (hb.valid hg hl ht hi), hb.rejected,
    min_eq_right hu, hb.Φ_late hg hl (ht.trans hu)]
  simp

theorem beta (hg : g ∈ Ioo (0:ℝ) 1) (hl : 0 < l) (ht : θ g l ≤ h g l)
    (hi : l ≤ I.rate) : I.β (rule g l b).policy = g*exp (-l) := by
  rw [Admission.Rule.beta (hb.valid hg hl ht hi)]
  let F := fun t => -(A g l * exp (l*(1-t)))/l
  have hd : ∀ t ∈ uIcc (h g l) 1, HasDerivAt F ((rule g l b).Φ t) t := by
    rw [uIcc_of_le (h_le hg hl)]
    intro t hmem
    rw [hb.Φ_late hg hl (ht.trans hmem.1)]
    have d := (((((hasDerivAt_id' t).const_sub 1).const_mul l).exp.const_mul
      (A g l)).neg.div_const l)
    convert d using 1
    field_simp

  change (∫ x in h g l..1, (rule g l b).Φ x) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hb.Φ_cont.intervalIntegrable _ _)]
  have he : exp (l*(1-h g l)) = 1+l*(g*exp (-l)/A g l) := by
    have := A_pos hg hl
    have := hg.1
    rw [h, sub_sub_cancel, mul_div_cancel₀ _ hl.ne', exp_log (by positivity)]
  unfold F
  rw [he, sub_self, mul_zero, exp_zero]
  have := A_pos hg hl
  field_simp
  ring

end Cut
end Sharp.IID.Common
