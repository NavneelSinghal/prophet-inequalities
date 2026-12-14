module

public import ProphetSecretary.Proofs.IID.RestrictedValue
public import ProphetSecretary.Proofs.IID.Ranks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal

namespace Sharp.IID.Cell
open Sharp.IID.Finite
open scoped Ranked

theorem f_pos {x : ℝ} (hx : 0 < x) : 0 < f x := by
  rw [f, ite_eq_right hx.ne']
  exact div_pos (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))) hx

theorem f_le_one {x : ℝ} (hx : 0 < x) : f x ≤ 1 := by
  rw [f, ite_eq_right hx.ne', div_le_iff₀ hx]
  linarith [add_one_le_exp (-x)]

/-- The first ordinary arrival in a cell of length t, with value zero on an empty cell. -/
def law (I : Ranked) (t : ℝ) : Law :=
  ENNReal.ofReal (exp (-(I.rate*t))) • Measure.dirac 0 +
  ENNReal.ofReal (t*f (I.rate*t)) • I.ν

variable (I : Ranked) {t : ℝ}

theorem weight_pos (ht : 0 < t) : 0 < t*f (I.rate*t) :=
  mul_pos ht (f_pos (mul_pos I.hr ht))

theorem offer_law (ht : 0 < t) : Offer (law I t) := by
  refine ⟨⟨?_⟩, ?_, ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      (I.input.2.2.2.2.smul_measure ENNReal.ofReal_ne_top)⟩
  · have hm : I.ν univ = ENNReal.ofReal I.rate := by
      rw [Ranked.ν, Measure.map_apply I.measurable MeasurableSet.univ, preimage_univ]
      simp [Ranked.ranks, volume_Ioo]
    have h := weight_pos I ht
    have hr := I.hr
    have ha : exp (-(I.rate*t)) + t*f (I.rate*t)*I.rate = 1 := by
      rw [f, ite_eq_right (mul_pos I.hr ht).ne']
      field_simp
      ring
    simp [law,hm,← ENNReal.ofReal_mul h.le,
      ← ENNReal.ofReal_add (exp_pos _).le (mul_pos h I.hr).le,ha]
  · have h := I.input.2.2.2.1
    rw [ae_iff] at h ⊢
    simp only [not_le] at h
    simp [law,h]

theorem law_step (ht : 0 < t) {u : ℝ} (hu : 0 ≤ u) :
    step (law I t) u = exp (-(I.rate*t))*u +
      (t*f (I.rate*t)) * (∫ z, max (I.x z) u ∂I.ranks) := by
  have hi : Integrable (fun x => max x u) I.ν := I.input.2.2.2.2.sup (integrable_const u)
  unfold step law
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    (hi.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, ENNReal.toReal_ofReal (exp_pos _).le,
    ENNReal.toReal_ofReal (weight_pos I ht).le, smul_eq_mul, smul_eq_mul, max_eq_right hu,
    Ranked.ν, integral_map (f := fun x => max x u) I.measurable.aemeasurable
      ((measurable_id.max measurable_const).aestronglyMeasurable)]

theorem law_tail (ht : 0 < t) {z : ℝ} (hz : 0 ≤ z) :
    tprob (law I t) z = (t*f (I.rate*t)) * I.ν.real (Ioi z) := by
  simp [tprob,law,Measure.real,Measure.dirac_apply' _ measurableSet_Ioi, hz.not_gt,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (weight_pos I ht).le]

end Sharp.IID.Cell
