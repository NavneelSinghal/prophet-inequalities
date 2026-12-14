module

public import ProphetSecretary.Proofs.Windows.StripEdge
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Midpoint lower sums for the initial window polygons. Antitonicity of
the capped profile gives a supporting line at every rank. Integrating such
a line over its symmetric cell proves the midpoint bound without requiring
the capped profile to be differentiable. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
namespace Sharp.Windows.Strip
open Profile

variable {g y M : ℝ} {U Uc : Fn} {e : ℕ → ℝ}

structure Samples (g y : ℝ) (U Uc : Fn) (e : ℕ → ℝ) : Prop where
  height : 0 ≤ y
  anti : AntitoneOn Uc (Icc 0 y)
  nn : ∀ j < 25, 0 ≤ e j
  lower : ∀ j < 25, e j ≤ gap g y U Uc (y*(2*j+1)/50)

/-- Convexity of the integral with variable lower limit, in supporting-line form. -/
private lemma tail_support (ha : AntitoneOn Uc (Icc 0 y))
    {m t : ℝ} (hm : m ∈ Icc 0 y) (ht : t ∈ Icc 0 y) :
    (∫ v in m..y, Uc v) + (-Uc m)*(t-m) ≤ ∫ v in t..y, Uc v := by
  have hi {a b : ℝ} (ha' : a ∈ Icc 0 y) (hb : b ∈ Icc 0 y) :
      IntervalIntegrable Uc volume a b :=
    (ha.mono (uIcc_subset_Icc ha' hb)).intervalIntegrable
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hi ht hm) (hi hm (right_mem_Icc.mpr (hm.1.trans hm.2)))
  rw [← he]
  rcases le_total t m with h|h
  · have H := intervalIntegral.integral_mono_on h intervalIntegrable_const (hi ht hm)
      (fun x hx => ha ⟨ht.1.trans hx.1,hx.2.trans hm.2⟩ hm hx.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at H
    linarith only [H]
  · have H := intervalIntegral.integral_mono_on h (hi hm ht) intervalIntegrable_const
      (fun x hx => ha hm ⟨hm.1.trans hx.1,hx.2.trans ht.2⟩ hx.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at H
    rw [intervalIntegral.integral_symm m t]
    linarith only [H]

theorem gap_support (ha : AntitoneOn Uc (Icc 0 y)) {m : ℝ} (hm : m ∈ Icc 0 y) :
    ∃ d : ℝ, ∀ t ∈ Icc 0 y, gap g y U Uc m + d*(t-m) ≤ gap g y U Uc t := by
  unfold gap
  rcases le_total (g*(y-m)) ((∫ v in m..y, Uc v) - ((∫ v in (0:ℝ)..1, U v)-1)) with h|h
  · rw [max_eq_right h]
    refine ⟨-Uc m, fun _ ht => le_max_of_le_right ?_⟩
    linarith only [tail_support ha hm ht]
  · rw [max_eq_left h]
    refine ⟨-g,fun _ _ => le_max_of_le_left ?_⟩
    exact le_of_eq (by ring)

theorem gap_convex (ha : AntitoneOn Uc (Icc 0 y)) :
    ConvexOn ℝ (Icc 0 y) (gap g y U Uc) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro t ht s hs a b ha' hb hab
  obtain ⟨d,hd⟩ := gap_support (g := g) (U := U) ha
    (convex_Icc _ _ ht hs ha' hb hab)
  let m := a • t + b • s
  refine le_trans (b := a * (gap g y U Uc m + d*(t-m)) +
    b * (gap g y U Uc m + d*(s-m))) ?_
    (add_le_add (mul_le_mul_of_nonneg_left (hd _ ht) ha')
      (mul_le_mul_of_nonneg_left (hd _ hs) hb))
  change gap g y U Uc m ≤ _
  have he : a*t+b*s = m := rfl
  linarith only [congrArg (fun z => z * (gap g y U Uc m - d*m)) hab,
    congrArg (fun z => d*z) he]

private def node (y : ℝ) (j : ℕ) := y * j / 25

private lemma cell {j : ℕ} (hy : 0 ≤ y) (hj : j < 25) :
    0 ≤ node y j ∧ node y j ≤ node y (j+1) ∧ node y (j+1) ≤ y := by
  have h : (j:ℝ) + 1 ≤ 25 := by exact_mod_cast hj
  unfold node
  push_cast
  refine ⟨by positivity, ?_, ?_⟩
  · linarith only [hy]
  · linarith only [mul_le_mul_of_nonneg_left h hy]

private lemma midpoint_sum {F : Fn} {p : ℕ → ℝ} (hy : 0 ≤ y)
    (hc : ContinuousOn F (Icc 0 y))
    (h : ∀ j < 25, ∃ d : ℝ, ∀ t ∈ Icc 0 y, p j + d*(t-y*(2*j+1)/50) ≤ F t) :
    y * (∑ j ∈ Finset.range 25, p j) / 25 ≤ ∫ t in (0:ℝ)..y, F t := by
  have hi {j : ℕ} (hj : j < 25) : IntervalIntegrable F volume (node y j) (node y (j+1)) :=
    let H := cell hy hj
    (hc.mono (Icc_subset_Icc H.1 H.2.2)).intervalIntegrable_of_Icc H.2.1
  have H := intervalIntegral.sum_integral_adjacent_intervals
    (a := node y) (n := 25) (fun _ hj => hi hj)
  rw [show node y 0 = 0 by simp [node], show node y 25 = y by norm_num [node]] at H
  rw [← H, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  obtain ⟨d,hd⟩ := h j hj'
  obtain ⟨hl,hm,hu⟩ := cell hy hj'
  let m := y * (2*j+1) / 50
  have hD : Continuous (fun t => d*(t-m)) :=
    continuous_const.mul (continuous_id'.sub continuous_const)
  have he := intervalIntegral.integral_mono_on hm
    ((intervalIntegrable_const (c := p j)).add (hD.intervalIntegrable _ _)) (hi hj')
    (fun t ht => hd _ (Icc_subset_Icc hl hu ht))
  refine le_trans (le_of_eq ?_) he
  rw [intervalIntegral.integral_add intervalIntegrable_const (hD.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _) intervalIntegrable_const,
    integral_id,intervalIntegral.integral_const,intervalIntegral.integral_const,
    smul_eq_mul,smul_eq_mul]
  unfold m node
  push_cast
  ring

namespace Samples
variable (hs : Samples g y U Uc e)
include hs

theorem cont : ContinuousOn (gap g y U Uc) (Icc 0 y) :=
  gap_cont hs.height (hs.anti.integrableOn_isCompact isCompact_Icc)

theorem mid_mem (j : ℕ) (hj : j < 25) : y*(2*j+1)/50 ∈ Icc (0:ℝ) y := by
  have hu : (j:ℝ) + 1 ≤ 25 := by exact_mod_cast hj
  have hy := hs.height
  exact ⟨by positivity, by linarith only [mul_le_mul_of_nonneg_left hu hy,hy]⟩

private lemma sample_line (j : ℕ) (hj : j < 25) :
    ∃ d : ℝ, ∀ t ∈ Icc 0 y, e j + d*(t-y*(2*j+1)/50) ≤ gap g y U Uc t := by
  obtain ⟨d,hd⟩ := gap_support (g := g) (U := U) hs.anti (hs.mid_mem j hj)
  exact ⟨d,fun _ ht => (add_le_add (hs.lower j hj) le_rfl).trans (hd _ ht)⟩

theorem mean (hM : M ≤ (∑ j ∈ Finset.range 25, e j) / 25) :
    y*M ≤ ∫ t in (0:ℝ)..y, gap g y U Uc t := by
  refine (mul_le_mul_of_nonneg_left hM hs.height).trans ?_
  rw [← mul_div_assoc]
  exact midpoint_sum hs.height hs.cont hs.sample_line

omit hs in
/-- The tangent at u needs a positive denominator only for the lower
sample e. It need not be admissible for the original gap function. -/
private lemma tangent {u x E e : ℝ} (he : 0 ≤ e) (hxn : 0 ≤ x)
    (hu : 0 < 1-u*e) (hx : 0 < 1-x*e) (hE : 0 < 1-x*E) :
    1/(1-u*e)^2*x - e*u^2/(1-u*e)^2 + (x/(1-x*e))^2*(E-e) ≤ x/(1-x*E) := by
  have ha : 1/(1-u*e)^2*x - e*u^2/(1-u*e)^2 ≤ x/(1-x*e) := by
    have hx' : 0 < 1-e*x := by rwa [mul_comm e]
    field_simp
    linarith only [mul_nonneg he (sq_nonneg (u-x))]
  refine (add_le_add ha le_rfl).trans ?_
  field_simp
  linarith only [mul_nonneg (pow_nonneg hxn 3) (sq_nonneg (E-e))]

private lemma sample_tangent {u x : ℝ} (hx : 0 ≤ x)
    (hden : ∀ t ∈ Icc 0 y, 0 < 1-x*gap g y U Uc t)
    (hu : ∀ j < 25, 0 < 1-u*e j) (j : ℕ) (hj : j < 25) :
    ∃ d : ℝ, ∀ t ∈ Icc 0 y,
      1/(1-u*e j)^2*x - e j*u^2/(1-u*e j)^2 + d*(t-y*(2*j+1)/50) ≤
        x/(1-x*gap g y U Uc t) := by
  obtain ⟨d,hd⟩ := hs.sample_line j hj
  have hx' : 0 < 1-x*e j :=
    (hden _ (hs.mid_mem j hj)).trans_le
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (hs.lower j hj) hx) _)
  refine ⟨(x/(1-x*e j))^2 * d, fun t ht => ?_⟩
  refine le_trans ?_ (tangent (hs.nn j hj) hx (hu _ hj) hx' (hden _ ht))
  rw [mul_assoc ((x/(1-x*e j))^2)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr (hd t ht))
    (sq_nonneg _))

theorem line {u a d : ℝ} (hden : ∀ j < 25, 0 < 1-u*e j)
    (ha : a ∈ Icc 0 (y*(∑ j ∈ Finset.range 25, 1/(1-u*e j)^2)/25))
    (hd : y*(∑ j ∈ Finset.range 25, e j*u^2/(1-u*e j)^2)/25 ≤ d) :
    0 ≤ a ∧ ∀ x : ℝ, 0 ≤ x → (∀ t ∈ Icc 0 y, 0 < 1-x*gap g y U Uc t) →
      a*x-d ≤ J y (gap g y U Uc) x := by
  refine ⟨ha.1,fun x hx hp => ?_⟩
  have hc : ContinuousOn (fun t => x/(1-x*gap g y U Uc t)) (Icc 0 y) :=
    continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul hs.cont))
      (fun t ht => (hp t ht).ne')
  have H := midpoint_sum (p := fun j => 1/(1-u*e j)^2*x - e j*u^2/(1-u*e j)^2)
    hs.height hc (hs.sample_tangent hx hp hden)
  rw [Finset.sum_sub_distrib,← Finset.sum_mul] at H
  refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_right ha.2 hx) hd) ?_
  exact le_trans (le_of_eq (by ring)) H

theorem empty :
    0 ≤ y ∧ ∀ x : ℝ, 0 ≤ x → (∀ t ∈ Icc 0 y, 0 < 1-x*gap g y U Uc t) →
      y*x-0 ≤ J y (gap g y U Uc) x := by
  refine hs.line (u := 0) (by simp) ⟨hs.height,?_⟩ ?_
  · simp
  · simp

end Samples
end Sharp.Windows.Strip
