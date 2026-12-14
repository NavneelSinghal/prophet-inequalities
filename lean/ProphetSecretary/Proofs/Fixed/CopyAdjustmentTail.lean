module

public import ProphetSecretary.Proofs.Fixed.CopyHazard
public import ProphetSecretary.Proofs.Fixed.CopyTotal
public import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.Copy
open Loss

variable {F : Reduction} {i : ℕ} {μ ν : Law}

namespace Adjust

attribute [local instance] uniform_prob

/-- Integrated strict tails in the original amount units. -/
def above (μ : Law) (x : ℝ) := ∫ y in Ioi x, μ.real (Ioi y)

theorem above_eq [IsFiniteMeasure μ] (hi : Integrable id μ) (x : ℝ) :
    above μ x = ∫ y, pos (y-x) ∂μ := by
  have hp : Integrable (fun y => pos (y-x)) μ :=
    (hi.sub (integrable_const _)).sup (integrable_const _)
  have hc := (measurePreserving_add_right volume x).restrict_preimage
    (measurableSet_Ioi (a := x))
  rw [show (fun y : ℝ => y+x) ⁻¹' Ioi x = Ioi 0 by ext y; simp] at hc
  rw [above, ← hc.integral_comp (MeasurableEquiv.addRight x).measurableEmbedding,
    hp.integral_eq_integral_meas_lt (.of_forall fun _ => le_max_right _ _)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have he : {y | t < pos (y-x)} = Ioi (t+x) := by
    ext y
    simp [pos,lt_max_iff,(show 0 < t from ht).not_gt,lt_sub_iff_add_lt]
  simp only [he]

theorem payment_split (h : F.base) (hi : i ∈ F.labels) (x t : ℝ) :
    (∫ y in Ioi x, t + y ∂F.E.G.law i) =
      F.tail i x * (t+x) + above (F.E.G.law i) x := by
  have ho := (h.1.1.1.choose_spec.2.2.1 i hi.1).1
  have := ho.1
  have hp : Integrable (fun y => pos (y-x)) (F.E.G.law i) :=
    (ho.2.2.sub (integrable_const _)).sup (integrable_const _)
  rw [above_eq ho.2.2,← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ioi x) (f := fun y => pos (y-x)) (fun y hy =>
      max_eq_right (sub_nonpos.mpr (le_of_not_gt hy)))]
  calc
    _ = ∫ y in Ioi x, (t+x) + pos (y-x) ∂F.E.G.law i := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      rw [pos,max_eq_left (sub_nonneg.mpr (show x < y from hy).le)]
      ring
    _ = _ := by
      rw [integral_add (integrable_const _) hp.integrableOn,setIntegral_const,smul_eq_mul]
      rfl

theorem total_above (h : F.base) {x : ℝ} (hx : 0 ≤ x) :
    above F.logTotal x = ∑' i : F.labels, ∫ y in Ioi x, F.logTail i y := by
  let := (finite_labels h).fintype
  rw [above,tsum_fintype,← integral_finsetSum _ (fun i _ =>
    (tails_integrable h i.2 hx).2.1)]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  rw [total_tail h (hx.trans (le_of_lt hy)),tsum_fintype]

theorem total_tails (h : F.base) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun y => F.logTotal.real (Ioi y)) (Ioi x) := by
  let := (finite_labels h).fintype
  have hi : IntegrableOn (fun y => ∑ i : F.labels, F.logTail i y) (Ioi x) :=
    integrable_finsetSum _ (fun i _ => (tails_integrable h i.2 hx).2.1)
  apply hi.congr_fun _ measurableSet_Ioi
  intro y hy
  dsimp only
  rw [total_tail h (hx.trans (le_of_lt hy)),tsum_fintype]

theorem total_nonneg (h : F.base) : ∀ᵐ y ∂F.logTotal, 0 ≤ y := by
  rw [Reduction.logTotal,ae_iff,Measure.sum_apply_of_countable]
  refine tsum_eq_zero_iff.mpr fun i => ae_iff.mp ?_
  exact (h.2.2.2.2.2.2.2.2.2.2 i i.2).2.2.2.1.mono fun _ hy => (d_pos h).le.trans hy.le

theorem total_int (h : F.base) : Integrable id F.logTotal := by
  have := total_finite h
  obtain ⟨B,hB⟩ := h.1.1.1
  have hb : ∀ᵐ y ∂F.logTotal, y ≤ B := by
    rw [ae_iff]
    simp only [not_le]
    change F.logTotal (Ioi B) = 0
    rw [← measureReal_eq_zero_iff, total_tail h hB.1]
    refine (tsum_congr (g := fun _ : F.labels => (0:ℝ)) ?_).trans tsum_zero
    intro i
    have ht : F.tail i B = 0 := by
      have := Loss.prob h i.2
      rw [Reduction.tail, measureReal_eq_zero_iff]
      simpa only [not_le,Ioi_def] using ae_iff.mp ((hB.2.2.1 i i.2.1).2)
    simp [Reduction.logTail,ht]
  refine Integrable.of_bound measurable_id.aestronglyMeasurable B ?_
  filter_upwards [total_nonneg h,hb] with y hn hy
  simpa only [id_eq,Real.norm_of_nonneg hn] using hy

end Adjust
end Sharp.Fixed.Copy
