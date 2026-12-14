module

public import ProphetSecretary.Proofs.Fixed.CopyAdjustmentPoint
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

variable {S : Set ℕ} {φ : Fn}

def lift (F : Reduction) (f : ℝ → ℝ → ℝ) (a : Pair) :=
  live F.plan a * f a.1 a.2

theorem avg {f : ℝ → ℝ → ℝ} (hi : Integrable (lift F f) timeLaw) :
    F.plan.average f = ∫ a, lift F f a ∂timeLaw := average_eq hi (fun _ _ _ => rfl)

theorem ae_time : ∀ᵐ a ∂timeLaw, a.2 ∈ Icc (0:ℝ) 1 :=
  Measure.quasiMeasurePreserving_snd.ae uniform_mem

/-- At each positive level y, survival and the current threshold determine
the coefficient of the tail integral. -/
def coeff (F : Reduction) (S : Set ℕ) (a : Pair) (y : ℝ) :=
  live F.plan a * survive F S a * ind (F.d + F.G*W F a < y)

theorem coeff_meas (h : F.base) (hr : Regular F) (hs : S ⊆ F.labels) :
    Measurable (Function.uncurry (coeff F S)) :=
  (((live_meas F.plan).mul (survive_meas h hr hs)).comp measurable_fst).mul
    (ind_meas (measurableSet_lt
      (measurable_const.add (measurable_const.mul ((W_meas hr).comp measurable_fst))) measurable_snd))

theorem coeff_bound (h : F.base) (hr : Regular F) (hs : S ⊆ F.labels) (a : Pair) (y : ℝ) :
    ‖coeff F S a y‖ ≤ 1 := by
  have hn := survive_mem h hr hs a
  unfold coeff live
  rw [norm_mul,norm_mul,Real.norm_of_nonneg hn.1]
  exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) hn.1) (ind_norm _)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hn.2).trans (ind_norm _))

theorem coeff_R (h : F.base) (hr : Regular F) (y : ℝ) :
    F.R y = ∫ a, coeff F F.labels a y ∂timeLaw := by
  have hm : Measurable (fun a => coeff F F.labels a y) :=
    (coeff_meas h hr subset_rfl).comp (measurable_id.prodMk measurable_const)
  apply average_eq (Integrable.of_bound hm.aestronglyMeasurable 1
    (.of_forall fun a => coeff_bound h hr subset_rfl a y))
  intro z t ht
  simp only [coeff,W_eq ht,survive_eq ht,Reduction.threshold,mul_assoc]

def term (F : Reduction) (S : Set ℕ) (φ : Fn) (z t : ℝ) :=
  F.survive S z t * ∫ y in Ioi (F.threshold z t), φ y

theorem term_eq (hr : Regular F) (S : Set ℕ) (φ : Fn) :
    lift F (term F S φ) =ᵐ[timeLaw]
      fun a => ∫ y in Ioi (0:ℝ), coeff F S a y * φ y := by
  filter_upwards [ae_time] with ⟨z,t⟩ ht
  have hx := (hr.choose_spec.2 z t ht).2
  change live F.plan (z,t) * term F S φ z t =
    ∫ y in Ioi (0:ℝ), coeff F S (z,t) y * φ y
  simp only [term,coeff,W_eq ht,survive_eq ht,mul_assoc]
  rw [integral_const_mul,integral_const_mul]
  have hφ : (fun y => ind (F.d + F.G*F.plan.W z t < y)*φ y) =
      (Ioi (F.threshold z t)).indicator φ := by
    funext y
    simp [ind,indicator,Reduction.threshold,ite_mul]
  rw [hφ,integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hx)]

theorem joint_int (h : F.base) (hr : Regular F) (hs : S ⊆ F.labels)
    (hi : IntegrableOn φ (Ioi 0)) :
    Integrable (Function.uncurry (fun a y => coeff F S a y * φ y))
      (timeLaw.prod (volume.restrict (Ioi (0:ℝ)))) := by
  have hm := (show Integrable φ (volume.restrict (Ioi 0)) from hi).comp_snd timeLaw
  refine hm.mono (((coeff_meas h hr hs).aestronglyMeasurable).mul
    hm.aestronglyMeasurable) ?_
  filter_upwards with a
  change ‖coeff F S a.1 a.2 * φ a.2‖ ≤ ‖φ a.2‖
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (coeff_bound h hr hs a.1 a.2)

theorem term_int (h : F.base) (hr : Regular F) (hs : S ⊆ F.labels)
    (hi : IntegrableOn φ (Ioi 0)) : Integrable (lift F (term F S φ)) timeLaw :=
  (joint_int h hr hs hi).integral_prod_left.congr (term_eq hr S φ).symm

theorem term_integral (h : F.base) (hr : Regular F) (hi : IntegrableOn φ (Ioi 0)) :
    (∫ a, lift F (term F F.labels φ) a ∂timeLaw) =
      ∫ y in Ioi (0:ℝ), F.R y * φ y := by
  rw [integral_congr_ae (term_eq hr _ _),integral_integral_swap (joint_int h hr subset_rfl hi)]
  simp_rw [coeff_R h hr,integral_mul_const]

theorem gap_int (h : F.base) (hr : Regular F) (hi : i ∈ F.labels) :
    Integrable (lift F (gap F i)) timeLaw := by
  have ht := tails_integrable h hi le_rfl
  refine ((term_int h hr subset_rfl ht.2.1).sub
    (term_int h hr (sdiff_subset (s := F.labels) (t := {i})) ht.1)).congr ?_
  filter_upwards [ae_time] with ⟨z,t⟩ hat
  have hx := tails_integrable h hi (hr.choose_spec.2 z t hat).2
  simp only [Pi.sub_apply,lift,term,gap,split_survival h hi z t]
  rw [integral_sub (Integrable.const_mul hx.2.1 _) hx.1,integral_const_mul]
  ring

end Adjust
end Sharp.Fixed.Copy
