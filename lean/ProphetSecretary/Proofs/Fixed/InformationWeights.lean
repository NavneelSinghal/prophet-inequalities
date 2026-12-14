module

public import ProphetSecretary.Proofs.Fixed.InformationMap
public import ProphetSecretary.Proofs.Fixed.Regular
public import ProphetSecretary.Proofs.Games.NextLabels
public import ProphetSecretary.Proofs.Games.LocalFiniteness
public import ProphetSecretary.Proofs.Games.SlotsTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Classical Sharp.Cloud
namespace Sharp.Fixed.Gain
open Loss Reduction Game

variable {F : Reduction} {A S : Finset ℕ} {s t B : ℝ} {i : ℕ}

namespace Info

def earlier (F : Reduction) (t : ℝ) : Set Pair :=
  {z | z.1 ≤ t ∧ z.2 ≤ F.d+F.G*F.plan.U (remaining (z.1,0,z.2))}

theorem regular_plan (h : F.base) (hp : F.standard) : Regular F :=
  regular (fun _ hg hν _ S _ => (Game.continuous_price hg hν S).mono Ioc_subset_Icc_self)
    h hp

theorem rem_mem (t : ℝ) : max 0 (min 1 (1-t)) ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem rem_eq (ht : t ∈ Icc 0 1) : max 0 (min 1 (1-t)) = 1-t := by
  rw [min_eq_right (sub_le_self 1 ht.1),max_eq_right (sub_nonneg.mpr ht.2)]

theorem pre_meas (hr : Regular F) :
    Measurable (fun t => F.d+F.G*F.plan.U (max 0 (min 1 (1-t)))) := by
  obtain ⟨w,hw,he⟩ := hr
  let c := fun t : ℝ => 1-max 0 (min 1 (1-t))
  have hc : Measurable c := by unfold c; fun_prop
  have heq : (fun t => F.d+F.G*F.plan.U (max 0 (min 1 (1-t)))) =
      fun t => F.d+F.G*Function.uncurry w (-1,c t) := by
    funext t
    have hh := rem_mem t
    have ht : c t ∈ Icc 0 1 := ⟨sub_nonneg.mpr hh.2,sub_le_self _ hh.1⟩
    rw [Function.uncurry_apply_pair,(he _ _ ht).1,Schedule.W,
      ite_eq_left (show c t < 1-(-1) by linarith [ht.2])]
    simp [c]
  rw [heq]
  exact measurable_const.add (measurable_const.mul (hw.comp (measurable_const.prodMk hc)))

theorem post_meas (hr : Regular F) :
    Measurable (fun t => F.d+F.G*F.plan.v (max 0 (min 1 (1-t)))) := by
  obtain ⟨w,hw,he⟩ := hr
  let c := fun t : ℝ => 1-max 0 (min 1 (1-t))
  have hc : Measurable c := by unfold c; fun_prop
  have heq : (fun t => F.d+F.G*F.plan.v (max 0 (min 1 (1-t)))) =
      fun t => F.d+F.G*Function.uncurry w (1,c t) := by
    funext t
    have hh := rem_mem t
    have ht : c t ∈ Icc 0 1 := ⟨sub_nonneg.mpr hh.2,sub_le_self _ hh.1⟩
    rw [Function.uncurry_apply_pair,(he _ _ ht).1,Schedule.W,
      ite_eq_right (show ¬c t < 1-1 by linarith [ht.1])]
    simp [c]
  rw [heq]
  exact measurable_const.add (measurable_const.mul (hw.comp (measurable_const.prodMk hc)))

theorem earlier_meas (hr : Regular F) (t : ℝ) : MeasurableSet (earlier F t) :=
  (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_le measurable_snd ((pre_meas hr).comp measurable_fst))

theorem earlier_prob (h : F.base) (hr : Regular F) (hu : MonotoneOn F.plan.U (Icc 0 1))
    (hi : i ∈ F.labels) (ht : t ∈ Ico 0 1) :
    (F.E.G.clocks i).real (earlier F t) = t-(∫ x in (1-t)..1, preTail F i x) := by
  have := Loss.prob h hi
  have hE := earlier_meas hr t
  rw [Game.clocks,ite_eq_left (show i ∈ F.E.G.active from hi.1),← integral_indicator_one hE,
    integral_prod ((earlier F t).indicator 1) ((integrable_const (1:ℝ)).indicator hE)]
  have he (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) :
      (∫ y, (earlier F t).indicator (1 : Pair → ℝ) (x,y) ∂F.E.G.law i) =
      (Ioc 0 t).indicator (fun z => 1-preTail F i (1-z)) x := by
    by_cases hxt : x ≤ t
    · let c := F.d+F.G*F.plan.U (1-x)
      have hd : (fun y => (earlier F t).indicator (1 : Pair → ℝ) (x,y)) =
          (Iic c).indicator (1 : ℝ → ℝ) := by
        funext y
        simp [indicator,earlier,hxt,remaining,rem_eq (Ioc_subset_Icc_self hx),c]
      rw [hd,integral_indicator_one measurableSet_Iic,indicator_of_mem
        (show x ∈ Ioc 0 t from ⟨hx.1,hxt⟩),← compl_Ioi,measureReal_compl measurableSet_Ioi,
        probReal_univ]
      rfl
    simp [indicator,earlier,hxt]
  rw [uniform,integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono he : _ =ᵐ[uniform] _),
    integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc_right ht.2.le),← intervalIntegral.integral_of_le ht.1,
    ]
  have hint := ((pre_int h hu hi (sub_nonneg.mpr ht.2.le) le_rfl (sub_le_self 1 ht.1)).comp_sub_left 1).symm
  rw [sub_self,sub_sub_cancel] at hint
  rw [
    intervalIntegral.integral_sub intervalIntegrable_const
      hint,
    intervalIntegral.integral_const,intervalIntegral.integral_comp_sub_left]
  simp

def qA (F : Reduction) (A : Finset ℕ) := ∏ i ∈ A, (1-F.E.pᵢ i)

theorem weight_eq (h : F.base) (hp : F.standard) (hu : MonotoneOn F.plan.U (Icc 0 1))
    (hS : ↑S ⊆ F.labels) (hA : A ⊆ S) (ht : t ∈ Ico 0 1) :
    (∏ i ∈ S, mass F i (1-t))*Gain.weight (tilted F (1-t)) S A =
      (coeff F.E.G S A t (earlier F t)).toReal*qA F A := by
  have hr := regular_plan h hp
  have hs : 1-t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2.le,sub_le_self _ ht.1⟩
  have hm (i : ℕ) (hi : i ∈ S) : mass F i (1-t)*tilted F (1-t) i =
      (1-t)*(1-F.E.pᵢ i) := mul_div_cancel₀ _ (mass_pos h hp hu (hS hi) hs).ne'
  have hn (i : ℕ) (hi : i ∈ S \ A) : mass F i (1-t)*(1-tilted F (1-t) i) =
      ((F.E.G.clocks i) (earlier F t)).toReal := by
    rw [mul_sub,mul_one,hm _ (Finset.mem_sdiff.mp hi).1,← measureReal_def,
      earlier_prob h hr hu (hS (Finset.mem_sdiff.mp hi).1) ht]
    unfold mass
    ring
  unfold Gain.weight coeff qA
  rw [ENNReal.toReal_mul,ENNReal.toReal_prod,ENNReal.toReal_pow,ENNReal.toReal_ofReal hs.1,
    ← Finset.prod_sdiff hA,mul_comm (∏ i ∈ A, tilted F (1-t) i),mul_mul_mul_comm,
    ← Finset.prod_mul_distrib,← Finset.prod_mul_distrib, Finset.prod_congr rfl hn,
    Finset.prod_congr (s₂ := A) rfl (fun i hi => hm i (hA hi)),
    Finset.prod_mul_distrib,Finset.prod_const,mul_assoc]

end Info
end Sharp.Fixed.Gain
