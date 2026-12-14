module

public import ProphetSecretary.Trials

/-! A comparison of weighted mean times by integration over pairs of times. -/

@[expose] public section
noncomputable section
open MeasureTheory (volume)
open Set

namespace Sharp.PS.Percentile
open intervalIntegral

theorem covariance {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1)
    (hm : ∀ u s : ℝ, 0 < u → u < s → s ≤ 1 → g s * f u ≤ g u * f s) :
    (∫ s in (0:ℝ)..1, s * g s) * (∫ s in (0:ℝ)..1, f s) ≤
      (∫ s in (0:ℝ)..1, s * f s) * (∫ s in (0:ℝ)..1, g s) := by
  have ht : ContinuousOn (fun s : ℝ => s) (uIcc 0 1) := continuousOn_id
  have htf := hf.continuousOn_mul ht
  have htg := hg.continuousOn_mul ht
  have hi (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
      s * g s * (∫ u in (0:ℝ)..1, f u) + f s * (∫ u in (0:ℝ)..1, u * g u) ≤
      s * f s * (∫ u in (0:ℝ)..1, g u) + g s * (∫ u in (0:ℝ)..1, u * f u) := by
    rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_const_mul,
      ← integral_add (hf.const_mul _) (htg.const_mul _),
      ← integral_add (hg.const_mul _) (htf.const_mul _)]
    refine integral_mono_on_of_le_Ioo zero_le_one
      ((hf.const_mul _).add (htg.const_mul _)) ((hg.const_mul _).add (htf.const_mul _)) ?_
    intro u hu
    rcases lt_trichotomy u s with h|rfl|h
    · linarith only [mul_le_mul_of_nonneg_left (hm u s hu.1 h hs.2.le) (sub_nonneg.mpr h.le)]
    · exact le_of_eq (by ring)
    · linarith only [mul_le_mul_of_nonneg_left (hm s u hs.1 h hu.2.le) (sub_nonneg.mpr h.le)]
  have hh := integral_mono_on_of_le_Ioo zero_le_one
    ((htg.mul_const _).add (hf.mul_const _)) ((htf.mul_const _).add (hg.mul_const _)) hi
  rw [integral_add (htg.mul_const _) (hf.mul_const _),
      integral_add (htf.mul_const _) (hg.mul_const _),
      integral_mul_const,integral_mul_const,integral_mul_const,integral_mul_const] at hh
  linarith only [hh]

end Sharp.PS.Percentile
