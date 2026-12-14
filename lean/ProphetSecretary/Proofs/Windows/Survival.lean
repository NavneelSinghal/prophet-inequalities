module

public import ProphetSecretary.Proofs.Windows.LogWeight
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! The product derivative identity in win.tex:155–168. The duration may
have atoms. We differentiate the integral of its tail almost everywhere. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Length
open Percentile

def tail (D : Fn) (v : ℝ) := uniform.real {u | v < D u}

lemma tail_anti (D : Fn) : Antitone (tail D) :=
  fun _ _ h => measureReal_mono (fun _ hx => lt_of_le_of_lt h hx)

lemma tail_integral {D f : Fn} (hD : Measurable D) (hf : Continuous f)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ v in a..b, f v * tail D v) =
      ∫ u, ∫ v in a..max a (min b (D u)), f v ∂volume ∂uniform := by
  let k (v u : ℝ) := if v < D u then f v else 0
  have hi : Integrable (Function.uncurry k) ((volume.restrict (Ioc a b)).prod uniform) := by
    have h : Integrable f (volume.restrict (Ioc a b)) := (hf.intervalIntegrable a b).1
    exact (h.comp_fst uniform).indicator (measurableSet_lt measurable_fst (hD.comp measurable_snd))
  rw [intervalIntegral.integral_of_le hab]
  refine Eq.trans ?_ ((integral_integral_swap hi).trans ?_)
  · apply integral_congr_ae
    refine ae_of_all _ fun v => ?_
    change f v * tail D v = ∫ u, {w | v < D w}.indicator (fun _ => f v) u ∂uniform
    rw [integral_indicator_const _ (measurableSet_lt measurable_const hD), smul_eq_mul, mul_comm]
    rfl
  · apply integral_congr_ae
    refine ae_of_all _ fun u => ?_
    change (∫ v in Ioc a b, (Iio (D u)).indicator f v) = _
    rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Measure.restrict_congr_set (Iio_ae_eq_Iic.inter (show Ioc a b =ᵐ[volume] Ioc a b from .rfl)),
      inter_comm, Ioc_inter_Iic]
    dsimp only
    rw [intervalIntegral.integral_of_le (le_max_left _ _)]
    rcases le_total a (min b (D u)) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, Ioc_eq_empty_of_le h, Ioc_eq_empty_of_le le_rfl]

variable {n : ℕ} {A : System n} {M : ℝ}

/-- Only the random durations need to be measurable. -/
structure Bounded (A : System n) (M : ℝ) : Prop where
  meas : ∀ i, Measurable (A.length i ∘ A.Q i)
  bound : ∀ i u, A.length i (A.Q i u) ∈ Icc 0 M

def density (A : System n) (i : Fin n) := tail (A.length i ∘ A.Q i)

lemma density_int (A : System n) (i : Fin n) (a b : ℝ) :
    IntervalIntegrable (density A i) volume a b := (tail_anti _).intervalIntegrable

lemma density_unit (A : System n) (i : Fin n) (s : ℝ) : density A i s ∈ unit :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

namespace Bounded
variable (h : Bounded A M)
include h

lemma pos_int (i : Fin n) (s : ℝ) :
    Integrable (fun u => pos (A.length i (A.Q i u) - s)) uniform := by
  refine Integrable.of_bound (((h.meas i).sub measurable_const).max
    measurable_const).aestronglyMeasurable (max (M-s) 0) ?_
  refine ae_of_all _ fun u => ?_
  simp only [pos, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ (0 : ℝ))]
  exact max_le_max (sub_le_sub_right (h.bound i u).2 s) le_rfl

lemma B_diff (i : Fin n) {a b : ℝ} (hab : a ≤ b) :
    A.B i b - A.B i a = ∫ v in a..b, density A i v := by
  have eq := tail_integral (h.meas i) (continuous_const (y := (1 : ℝ))) hab
  simp only [one_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one] at eq
  unfold System.B density
  rw [eq, sub_sub_sub_cancel_left, ← integral_sub (h.pos_int i a) (h.pos_int i b)]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  simp only [pos, Function.comp_apply]
  rcases le_total (A.length i (A.Q i u)) a with ha | ha
  · rw [min_eq_right (ha.trans hab), max_eq_left ha, max_eq_right (sub_nonpos.mpr ha),
      max_eq_right (sub_nonpos.mpr (ha.trans hab)), sub_self, sub_self]
  · rw [max_eq_left (sub_nonneg.mpr ha), max_eq_right (le_min hab ha)]
    rcases le_total (A.length i (A.Q i u)) b with hb | hb
    · rw [min_eq_right hb, max_eq_right (sub_nonpos.mpr hb), sub_zero]
    · rw [min_eq_left hb, max_eq_left (sub_nonneg.mpr hb)]
      abel

lemma B_primitive (i : Fin n) (a : ℝ) :
    A.B i = fun x => A.B i a + ∫ v in a..x, density A i v := by
  ext x
  rcases le_total a x with hax | hax
  · rw [← h.B_diff i hax]; abel
  · rw [intervalIntegral.integral_symm, ← h.B_diff i hax]; abel

lemma B_lipschitz (i : Fin n) : LipschitzWith 1 (A.B i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, h.B_primitive i y]
  simp only [intervalIntegral.integral_same, add_zero, add_sub_cancel_left]
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (f := density A i)
    (C := 1) (fun u _ => ?_)).trans (by rw [one_mul])
  rw [Real.norm_eq_abs, abs_of_nonneg (density_unit A i u).1]
  exact (density_unit A i u).2

lemma B_mono (i : Fin n) : Monotone (A.B i) := by
  intro x y hxy
  rw [← sub_nonneg, h.B_diff i hxy]
  exact intervalIntegral.integral_nonneg hxy (fun u _ => (density_unit A i u).1)

lemma B_end (i : Fin n) : A.B i M = 1 := by
  have eq (u : ℝ) : pos (A.length i (A.Q i u) - M) = 0 :=
    max_eq_right (sub_nonpos.mpr (h.bound i u).2)
  simp [System.B, eq]

lemma others_cont (i : Fin n) : Continuous (A.others i) :=
  continuous_finsetProd _ (fun j _ => (h.B_lipschitz j).continuous)

lemma S_ac (a b : ℝ) : AbsolutelyContinuousOnInterval A.S a b := by
  unfold System.S
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h.B_lipschitz i).lipschitzOnWith.absolutelyContinuousOnInterval.fun_mul ih

lemma product_identity (a : ℝ) :
    1 - A.S a = ∑ i, ∫ v in a..M, A.others i v * density A i v := by
  have he : A.S M = 1 := Finset.prod_eq_one fun i _ => h.B_end i
  rw [← he, ← (h.S_ac a M).integral_deriv_eq_sub,
    ← intervalIntegral.integral_finsetSum (fun i _ =>
      (density_int A i a M).continuousOn_mul (h.others_cont i).continuousOn)]
  have hd (i : Fin n) : ∀ᵐ v : ℝ, v ∈ uIcc a M → HasDerivAt (A.B i) (density A i v) v := by
    filter_upwards [(density_int A i a M).ae_hasDerivAt_integral] with v hv hv'
    rw [h.B_primitive i a]
    exact (hv hv' a (by simp)).const_add _
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ae_all_iff.mpr hd] with v hv hvm
  exact (HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => hv i
    (uIoc_subset_uIcc hvm))).deriv

end Bounded
end Sharp.Windows.Length
