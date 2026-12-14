module

public import ProphetSecretary.Proofs.Fixed.CopyData
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.Copy
open Loss
variable {F : Reduction} {φ : Fn} {z t : ℝ}


/-! Survival is absolutely continuous, even for atomic mark distributions.
Its negative derivative is the sum of the arrival densities of winning labels. -/

theorem survive_prod (F : Reduction) (S : Finset ℕ) (z t : ℝ) :
    F.survive (S : Set ℕ) z t = ∏ i ∈ S, (1 - F.qualifies i z t) := by
  rw [Reduction.survive,tprod_fintype]
  exact (Finset.prod_subtype (p := (· ∈ (S : Set ℕ))) S (fun _ => Iff.rfl)
    (fun i => 1-F.qualifies i z t)).symm

theorem finite_labels (h : F.base) : F.labels.Finite := h.2.2.1.subset fun _ hi => hi.1

theorem tail_int (h : F.base) (hr : Regular F) {i : ℕ} (hi : i ∈ F.labels) (z : ℝ) :
    IntervalIntegrable (fun t => F.tail i (F.threshold z t)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hm : Measurable (fun t => F.tail i (F.d + F.G * W F (z,t))) :=
    (tail_meas h hi).comp (measurable_const.add (measurable_const.mul
      ((W_meas hr).comp (measurable_const.prodMk measurable_id))))
  have he : (fun t => F.tail i (F.d + F.G * W F (z,t))) =ᵐ[uniform]
      (fun t => F.tail i (F.threshold z t)) := by
    filter_upwards [uniform_mem] with t ht
    rw [W_eq ht, Reduction.threshold]
  refine Integrable.of_bound (hm.aestronglyMeasurable.congr he) (F.E.pᵢ i) ?_
  filter_upwards [uniform_mem] with t ht
  have ht' := tail_mem h hi (hr.choose_spec.2 z t ht).2
  rw [Real.norm_of_nonneg ht'.1]
  exact ht'.2

theorem survive_ac (h : F.base) (hr : Regular F) (z : ℝ) :
    AbsolutelyContinuousOnInterval (F.survive F.labels z) 0 1 := by
  have aux (S : Finset ℕ) (hs : ↑S ⊆ F.labels) :
      AbsolutelyContinuousOnInterval (fun t => ∏ i ∈ S, (1-F.qualifies i z t)) 0 1 := by
    have hc : AbsolutelyContinuousOnInterval (fun _ => (1:ℝ)) 0 1 :=
      (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using hc
    | @insert i S hi ih =>
      have hi' : i ∈ F.labels := hs (Finset.mem_insert_self _ _)
      simp only [Finset.prod_insert hi]
      exact (hc.sub ((tail_int h hr hi' z).absolutelyContinuousOnInterval_intervalIntegral
        left_mem_uIcc)).fun_mul (ih fun _ hj => hs (Finset.mem_insert_of_mem hj))
  let S := (finite_labels h).toFinset
  have he : (S : Set ℕ) = F.labels := (finite_labels h).coe_toFinset
  exact (aux S he.subset).congr fun t _ => by dsimp only; rw [← survive_prod,he]

theorem survive_deriv (h : F.base) (hr : Regular F) (z : ℝ) :
    ∀ᵐ t : ℝ, t ∈ unit → HasDerivAt (F.survive F.labels z) (-hazard F z t) t := by
  let S := (finite_labels h).toFinset
  have he : (S : Set ℕ) = F.labels := (finite_labels h).coe_toFinset
  have hs : ∀ i, i ∈ S ↔ i ∈ F.labels := fun _ => (finite_labels h).mem_toFinset
  have ha : ∀ᵐ t : ℝ, ∀ i ∈ S, t ∈ uIcc (0:ℝ) 1 →
      HasDerivAt (F.qualifies i z) (F.tail i (F.threshold z t)) t := by
    refine S.eventually_all.mpr fun i hi => ?_
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral (tail_int h hr ((hs i).mp hi) z)] with t ht hu
    exact ht hu 0 left_mem_uIcc
  filter_upwards [ha] with t ht
  intro hu
  have hu' : t ∈ uIcc (0:ℝ) 1 := by rwa [uIcc_of_le zero_le_one]
  have hd (i : ℕ) (hi : i ∈ S) :
      HasDerivAt (fun u => 1-F.qualifies i z u) (-F.tail i (F.threshold z t)) t :=
    (ht i hi hu').const_sub _
  have he' : (fun u => ∏ i ∈ S, (1-F.qualifies i z u)) = F.survive F.labels z := by
    funext u; rw [← survive_prod,he]
  have hp := HasDerivAt.fun_finsetProd hd
  rw [he'] at hp
  apply hp.congr_deriv
  let := (finite_labels h).fintype
  rw [hazard,tsum_fintype,← Finset.sum_subtype (p := (· ∈ F.labels)) S hs
    (fun i => F.survive (F.labels \ {i}) z t * F.tail i (F.threshold z t)),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [smul_eq_mul,mul_neg,← survive_prod,Finset.coe_erase,he]

theorem hazard_int (h : F.base) (hr : Regular F) (z : ℝ) :
    IntervalIntegrable (hazard F z) volume 0 1 := by
  refine (survive_ac h hr z).intervalIntegrable_deriv.neg.congr_ae ?_
  rw [uIoc_of_le zero_le_one]
  refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
  filter_upwards [survive_deriv h hr z] with t ht hu
  rw [Pi.neg_apply,(ht (Ioc_subset_Icc_self hu)).deriv,neg_neg]

end Sharp.Fixed.Copy
