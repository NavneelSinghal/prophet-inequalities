module

public import ProphetSecretary.Proofs.FO.ArrivalStieltjes
public import ProphetSecretary.Proofs.FO.SpeedsBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring

/-! The two survival identities of free-order.tex lines 353–396. The factors
Sᵢ are evaluated by substitution with respect to the hazard measure. To evaluate
their product we make the same substitution with respect to the measure dT. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.FO.Arrival

variable {n : ℕ} {X : Family n} {a : Fin n → ℝ}

variable {g r : ℝ}

theorem upper (hX : Regular X) : ∀ a, Speeds a → ∀ r, 0 ≤ r → T X a r ≤ 1 :=
  fun _ ha _ hr => T_le_one hX ha hr

def dTi (X : Family n) (a : Fin n → ℝ) (i : Fin n) :=
  weighted (dropLaw X a i) (fun u => a i*u)

def dT (X : Family n) (a : Fin n → ℝ) := Measure.sum (dTi X a)

theorem speed_bound (hX : Regular X) (ha : Speeds a) (i : Fin n) :
    ∀ᵐ r ∂dropLaw X a i, a i*r ∈ Icc 0 1 := by
  filter_upwards [drop_support hX ha i] with r hr
  exact ⟨mul_nonneg (ha.1 i).le hr.1, by rw [mul_comm]; exact (le_div_iff₀ (ha.1 i)).mp hr.2⟩

theorem speed_nn (hX : Regular X) (ha : Speeds a) (i : Fin n) :
    0 ≤ᵐ[dropLaw X a i] (fun u => a i*u) :=
  (speed_bound hX ha i).mono fun _ h => h.1

theorem speed_int (hX : Regular X) (ha : Speeds a) (i : Fin n) :
    Integrable (fun u => a i*u) (dropLaw X a i) := by
  have := drop_prob hX ha i
  apply (integrable_const 1).mono' (measurable_const.mul measurable_id).aestronglyMeasurable
  filter_upwards [speed_bound hX ha i] with u hu
  change ‖a i*u‖ ≤ (1 : ℝ)
  simpa only [Real.norm_eq_abs, abs_of_nonneg hu.1] using hu.2

theorem dTi_finite (hX : Regular X) (ha : Speeds a) (i : Fin n) :
    IsFiniteMeasure (dTi X a i) :=
  weighted_finite (speed_int hX ha i) (speed_nn hX ha i)

theorem dT_finite (hX : Regular X) (ha : Speeds a) : IsFiniteMeasure (dT X a) := by
  have := dTi_finite hX ha
  unfold dT
  infer_instance

theorem dT_atomless (hX : Regular X) (ha : Speeds a) : NullSingletonClass (dT X a) := by
  have := drop_noAtoms hX ha
  have h (i : Fin n) : NullSingletonClass (dTi X a i) := weighted_noAtoms _ _
  constructor
  intro r
  simp [dT]

theorem cum_T (hX : Regular X) (ha : Speeds a) (hr : 0 ≤ r) :
    cum (dT X a) r = T X a r := by
  have := dTi_finite hX ha
  rw [cum, dT, Measure.real, Measure.sum_fintype, sum_apply,
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (weighted_cum (speed_int hX ha i) (speed_nn hX ha i) r).trans (T_term hX ha i hr)

theorem T_mem (hX : Regular X) (ha : Speeds a) (hr : 0 ≤ r) : T X a r ∈ Icc 0 1 :=
  ⟨(cum_T hX ha hr) ▸ (show 0 ≤ cum (dT X a) r from measureReal_nonneg), T_le_one hX ha hr⟩

theorem integral_kernel (hg : g ∈ Ioo 0 1) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (∫ x in (0:ℝ)..t, kernelP g x) = -log (1-g*t) := by
  have hn (x : ℝ) (hx : x ∈ uIcc 0 t) : 1 - g*x ≠ 0 := by
    rw [uIcc_of_le ht.1] at hx
    exact (Choice.kernel_den_pos hg (hx.2.trans ht.2)).ne'
  have hc : ContinuousOn (kernelP g) (uIcc 0 t) :=
    continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) hn
  have hd (x : ℝ) (hx : x ∈ uIcc 0 t) :
      HasDerivAt (fun y => -log (1-g*y)) (kernelP g x) x := by
    simpa only [mul_one, neg_div, neg_neg, kernelP] using!
      ((((hasDerivAt_id' x).const_mul g).const_sub 1).log (hn x hx)).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp

/-- Summing the hazards yields the negative log survival probability. -/
theorem sum_hazard (hX : Regular X) (hg : g ∈ Ioo 0 1) (ha : Speeds a) (hr : 0 ≤ r) :
    (∑ i, hazard X g a i r) = -log (1 - g*T X a r) := by
  have := dTi_finite hX ha
  have := dT_finite hX ha
  have := dT_atomless hX ha
  have hc : ContinuousOn (fun u => kernelP g (T X a u)) (Icc 0 r) :=
    continuousOn_const.div (continuousOn_const.sub
      (continuousOn_const.mul (Choice.T_cont hX a).continuousOn))
      fun _ hu => (Choice.kernel_den_pos hg (T_le_one hX ha hu.1)).ne'
  calc
    _ = ∫ u in Icc 0 r, kernelP g (T X a u) ∂dT X a := by
      rw [dT, Measure.restrict_sum _ measurableSet_Icc, Measure.sum_fintype,
        integral_finsetSum_measure (fun _ _ => hc.integrableOn_Icc)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dTi, weighted_setIntegral (w := fun u => a i*u) (measurable_const.mul measurable_id)
        (speed_nn hX ha i) _ _ measurableSet_Icc]
      exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
    _ = ∫ u in Icc 0 r, kernelP g (cum (dT X a) u) ∂dT X a :=
      setIntegral_congr_fun measurableSet_Icc fun u hu => congrArg (kernelP g) (cum_T hX ha hu.1).symm
    _ = _ := by
      have hm : Measurable (kernelP g) :=
        measurable_const.div (measurable_const.sub (measurable_const.mul measurable_id))
      rw [integral_cum _ hr hm, cum_T hX ha hr, integral_kernel hg (T_mem hX ha hr)]

def survival (X : Family n) (g : ℝ) (a : Fin n → ℝ) (i : Fin n) (r : ℝ) :=
  exp (-hazard X g a i r)

theorem survival_prod (hX : Regular X) (hg : g ∈ Ioo 0 1) (ha : Speeds a) (hr : 0 ≤ r) :
    (∏ i, survival X g a i r) = 1 - g*T X a r := by
  unfold survival
  rw [← Real.exp_sum, Finset.sum_neg_distrib, sum_hazard hX hg ha hr,
    neg_neg, exp_log (Choice.kernel_den_pos hg (T_le_one hX ha hr))]

def density (X : Family n) (g : ℝ) (a : Fin n → ℝ) (i : Fin n) (r : ℝ) :=
  kernelP g (T X a r) * survival X g a i r

theorem rival_density (hX : Regular X) (hg : g ∈ Ioo 0 1) (ha : Speeds a)
    (i : Fin n) (hr : 0 ≤ r) :
    density X g a i r * (∏ j ∈ Finset.univ.erase i, survival X g a j r) = g := by
  rw [density, mul_assoc, Finset.mul_prod_erase _ (fun j => survival X g a j r)
    (Finset.mem_univ _), survival_prod hX hg ha hr, kernelP,
    div_mul_cancel₀ _ (Choice.kernel_den_pos hg (T_le_one hX ha hr)).ne']

def dG (X : Family n) (g : ℝ) (a : Fin n → ℝ) (i : Fin n) :=
  weighted (dropLaw X a i) (density X g a i)

theorem density_nn (hX : Regular X) (hg : g ∈ Ioo 0 1) (ha : Speeds a) (i : Fin n) :
    0 ≤ᵐ[dropLaw X a i] density X g a i :=
  (drop_support hX ha i).mono fun _ hu => (Choice.load_integrand (upper hX) hg ha i hu.1).1

theorem density_meas (hX : Regular X) (hg : g ∈ Ioo 0 1) (ha : Speeds a) (i : Fin n) :
    Measurable (density X g a i) :=
  Choice.load_meas (upper hX) hX hg ha i

theorem dG_finite (hX : Regular X) (hg : g ∈ Ioo 0 1) (ha : Speeds a) (i : Fin n) :
    IsFiniteMeasure (dG X g a i) :=
  weighted_finite (Choice.load_integrable (upper hX) hX hg ha i) (density_nn hX hg ha i)

theorem dG_mass (hX : Regular X) (hg : g ∈ Ioo 0 1) (ha : Speeds a) (i : Fin n) :
    dG X g a i univ = ENNReal.ofReal (load X g a i) := by
  rw [dG, weighted, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (f := density X g a i) (Choice.load_integrable (upper hX) hX hg ha i)
      (density_nn hX hg ha i)]
  rfl

theorem dG_support (hX : Regular X) (ha : Speeds a) (g : ℝ) (i : Fin n) :
    ∀ᵐ u ∂dG X g a i, u ∈ Icc 0 (1 / a i) :=
  (withDensity_absolutelyContinuous _ _).ae_le (drop_support hX ha i)

theorem integral_exp_neg (b : ℝ) : (∫ y in (0:ℝ)..b, exp (-y)) = 1-exp (-b) := by
  have hd (y : ℝ) (_ : y ∈ uIcc 0 b) :
      HasDerivAt (fun z => -exp (-z)) (exp (-y)) y := by
    simpa using! (hasDerivAt_id' y).neg.exp.neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((show Continuous (fun x : ℝ => exp (-x)) from Real.continuous_exp.comp
      continuous_id.neg).intervalIntegrable ..)]
  simp [sub_eq_add_neg, add_comm]

/-- A qualifying arrival has subdistribution aᵢ u dGᵢ = −dSᵢ. -/
theorem survival_single (hX : Regular X) (hg : g ∈ Ioo 0 1) (ha : Speeds a)
    (i : Fin n) (hr : 0 ≤ r) :
    (∫ u in Icc 0 r, a i*u ∂dG X g a i) = 1 - survival X g a i r := by
  have := drop_noAtoms hX ha i
  let w := fun u => kernelP g (T X a u) * (a i*u)
  let μ := weighted (dropLaw X a i) w
  have hi := Choice.hazard_integrable (upper hX) hX hg ha i
  have hn : 0 ≤ᵐ[dropLaw X a i] w :=
    (drop_support hX ha i).mono fun _ hu => (Choice.hazard_integrand (upper hX) hg ha i hu).1
  have : IsFiniteMeasure μ := weighted_finite hi hn
  have : NullSingletonClass μ := weighted_noAtoms _ _
  have he : cum μ = hazard X g a i := funext (weighted_cum hi hn)
  calc
    _ = ∫ u in Icc 0 r, exp (-cum μ u) ∂μ := by
      rw [he, dG, weighted_setIntegral (density_meas hX hg ha i) (density_nn hX hg ha i)
        _ _ measurableSet_Icc, weighted_setIntegral (Choice.hazard_meas hX g a i) hn
        _ _ measurableSet_Icc]
      apply integral_congr_ae
      refine Eventually.of_forall fun u => ?_
      unfold density survival
      ring
    _ = _ := by
      rw [integral_cum _ hr (show Measurable (fun y : ℝ => exp (-y)) from
        measurable_id.neg.exp), integral_exp_neg, he, survival]

end Sharp.FO.Arrival
