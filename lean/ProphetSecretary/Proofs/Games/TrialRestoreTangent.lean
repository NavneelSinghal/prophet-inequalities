module

public import ProphetSecretary.Proofs.Games.TrialTangent
import Mathlib.Tactic.Linarith

/-! Comparing gains at shifted continuation prices. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud

namespace Sharp.PS.Restore
open Flow

private theorem below_integral (μ : Law) [IsFiniteMeasure μ] (u a : ℝ) :
    (∫ x, if x ≤ u then a else 0 ∂μ) = (μ.real univ - μ.real (Ioi u))*a := by
  change (∫ x, (Iic u).indicator (fun _ => a) x ∂μ) = _
  rw [integral_indicator measurableSet_Iic,setIntegral_const,smul_eq_mul,← compl_Ioi,
    measureReal_compl measurableSet_Ioi]

private theorem tail_tangent {μ : Law} [IsFiniteMeasure μ] (hi : Integrable id μ) (u v : ℝ) :
    gain μ u - gain μ v ≤ μ.real (Ioi u) * (v-u) := by
  have ht := Trial.tangent hi u v zero_le_one
  simp only [one_mul,Trial.totalGain,below_integral] at ht
  linarith only [ht]

theorem gain_tangent {R G : Law} [IsFiniteMeasure R] [IsFiniteMeasure G]
    (hr : Integrable id R) (hg : Integrable id G) {z k u v : ℝ}
    (hk : k ∈ Icc (0:ℝ) z) (hu : 0 < u) (_hv : 0 ≤ v)
    (he : ∀ x ≥ 0, gain R x = gain G (x+z)) :
    gain R u - gain G v + R.real univ * (u+k-v) ≤
      ∫ x, if x ≤ u then u+k-v else 0 ∂R := by
  rw [below_integral]
  have hzk := mul_le_mul_of_nonneg_left hk.2
    (show 0 ≤ R.real (Ioi u) from measureReal_nonneg)
  rcases le_total z v with hz|hz
  · have ht := tail_tangent hr u (v-z)
    rw [he _ (sub_nonneg.mpr hz),sub_add_cancel] at ht
    linarith only [ht,hzk]
  · -- The gain drop from z to z+u is between the two endpoint tail masses times u.
    have ht := tail_tangent hr u 0
    rw [he 0 le_rfl,zero_add] at ht
    have hw := tail_tangent hg z (u+z)
    rw [← he u hu.le] at hw
    have htail : R.real (Ioi u) ≤ G.real (Ioi z) := by
      apply (mul_le_mul_iff_left₀ hu).mp
      linarith only [ht,hw]
    have hle := mul_le_mul_of_nonneg_right htail (sub_nonneg.mpr hz)
    linarith only [ht,hzk,hle,tail_tangent hg z v]

end Sharp.PS.Restore
