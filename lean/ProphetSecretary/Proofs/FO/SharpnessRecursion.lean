module

public import ProphetSecretary.Proofs.FO.SharpnessPrize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.FO.Extreme
open Quad IID.Finite
variable {g u v : ℝ} {n : ℕ}

/- free-order.tex:1859–1878. Sample the limiting continuation at times
k/n. The variation of the rate between consecutive times telescopes,
so we can compare the finite recursion directly with the limiting one. -/

lemma step_contraction {μ : Law} (hμ : Offer μ) (x y : ℝ) :
    |step μ x - step μ y| ≤ |x-y| := by
  let := hμ.1
  have hi := step_integrable hμ x
  have hj := step_integrable hμ y
  have h := integral_mono (hi.sub hj).norm (integrable_const |x-y|) (fun z => by
    simp only [Pi.sub_apply,Real.norm_eq_abs]
    rw [max_comm z x, max_comm z y]
    exact abs_max_sub_max_le_abs x y z)
  simp only [Pi.sub_apply,integral_const,probReal_univ,one_smul] at h
  rw [step,step,← integral_sub hi hj,← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans h

lemma local_error (hg : g ∈ Ioo (0:ℝ) 1) (hn : 0 < n)
    (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u ≤ v)
    (ht : time g v - time g u = 1/n) :
    n*|step (exampleLaw g n) (B g u) - B g v| ≤ density g u - density g v + err g n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨hl,hh⟩ := B_incr hg hu hv huv
  rw [ht,one_div, inv_mul_le_iff₀ hn'] at hl
  rw [ht,one_div, le_inv_mul_iff₀ hn'] at hh
  have he := gain_bounds hg hn ⟨hu,huv.trans hv⟩
  have h0 := he.1.trans he.2
  have ha := abs_mul (n:ℝ) (step (exampleLaw g n) (B g u)-B g v)
  rw [abs_of_pos hn'] at ha
  rw [← ha,abs_le]
  constructor <;> linarith [he.1,he.2]

lemma recursion_error (hg : g ∈ Ioo (0:ℝ) 1) (hn : 0 < n) (k : ℕ)
    (hv : v ∈ Icc (0:ℝ) 1) (ht : time g v = k/(n:ℝ)) :
    n*|V (exampleLaw g n) k - B g v| ≤ density g 0 - density g v + k*err g n := by
  induction k generalizing v with
  | zero =>
    have he := (time_mono hg).injective (show time g v = time g 0 by simpa using ht)
    simp [he,V]
  | succ k ih =>
    have hc : Continuous (time g) :=
      continuous_iff_continuousAt.mpr fun x => (time_deriv hg x).continuousAt
    have hk : (k:ℝ)/n ∈ Icc (time g 0) (time g v) := by
      rw [time_zero,ht,Nat.cast_succ]
      exact ⟨by positivity,div_le_div_of_nonneg_right (by linarith) (by positivity)⟩
    obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc hv.1 hc.continuousOn hk
    have h1 := ih ⟨hu.1,hu.2.trans hv.2⟩ hu'
    have h2 := local_error hg hn hu.1 hv.2 hu.2 (by rw [ht,hu',Nat.cast_succ,add_div]; ring)
    rw [V,Nat.cast_succ]
    have h3 := step_contraction (example_offer hg hn) (V (exampleLaw g n) k) (B g u)
    have h4 := (abs_sub_le _ _ (B g v)).trans (add_le_add_left h3 _)
    linarith [mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α:=ℝ) n)]

theorem continuation_limit (hg : g ∈ Ioo (0:ℝ) 1) (hJ : J g = 1) :
    Tendsto (fun n => V (exampleLaw g n) n) atTop (𝓝 (B g 1)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (tendsto_const_nhds (x:=density g 0 - density g 1)).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h' := h.add (err_limit g)
  rw [zero_add] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
    (.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have he := recursion_error hg hn n (v:=1) (by simp) (by rw [time_end hg hJ,div_self hn'.ne'])
  rw [Real.norm_eq_abs]
  apply le_of_mul_le_mul_left _ hn'
  rw [mul_add,mul_div_cancel₀ _ hn'.ne']
  exact he

end Sharp.FO.Extreme
