module

public import ProphetSecretary.Proofs.Games.Sample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The shortfall argument in ps/cap.tex, Lemma lem:moment. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Moment
open Game

variable {G : Game} {B : ℝ}

theorem excess_zero (G : Game) (x : ℝ) :
    G.excess 0 x = ∫ w, pos (x-G.M w) ∂G.sample := by
  simp [excess,rivals,M]

theorem integrable_shortfall (h : G.bounded B) (x : ℝ) :
    Integrable (fun w => pos (x-G.M w)) G.sample := by
  have := sample_prob h
  exact ((integrable_const x).sub (integrable_M h)).sup (integrable_const 0)

theorem continuous_excess (h : G.bounded B) : Continuous (G.excess 0) := by
  have := sample_prob h
  refine (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro x y
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,excess_zero,excess_zero,
    ← integral_sub (integrable_shortfall h x) (integrable_shortfall h y)]
  refine abs_integral_le_integral_abs.trans ?_
  have hi := ((integrable_shortfall h x).sub (integrable_shortfall h y)).abs
  have he := integral_mono hi (integrable_const |x-y|) (fun w => by
    simpa only [Pi.sub_apply,pos,sub_sub_sub_cancel_right] using
      abs_max_sub_max_le_abs (x-G.M w) (y-G.M w) 0)
  rw [integral_const,probReal_univ,one_smul] at he
  exact he

theorem excess_lower (h : G.bounded B) (A : Set Sample) (x : ℝ) :
    G.sample.real A * x - (∫ w in A, G.M w ∂G.sample) ≤ G.excess 0 x := by
  have := sample_prob h
  rw [excess_zero]
  have hi := integrable_shortfall h x
  have hm := (integrable_M h).integrableOn (s := A)
  refine le_trans ?_ (integral_mono_measure (Measure.restrict_le_self (s := A))
    (.of_forall fun _ => le_max_right _ _) hi)
  rw [← smul_eq_mul,← setIntegral_const,← integral_sub (integrable_const _) hm]
  exact integral_mono ((integrable_const _).sub hm) hi.integrableOn
    (fun _ => le_max_left _ _)

/-- Continuity selects the lower branch of the shortfall inequality.
The maximizing level is aβ/√(1+aβ²), with a = c/(1-c). -/
theorem optimize {a β m : ℝ} {ψ : ℝ → ℝ} (ha : 0 < a) (hβ : 0 < β)
    (hc : Continuous ψ) (hz : ψ 0 = 0)
    (hq : ∀ x ≥ 0, a ≤ x^2 + a*(1-ψ x)^2)
    (hm : ∀ x, β*x-m ≤ ψ x) :
    sqrt (1+a*β^2)-1 ≤ m := by
  let z := sqrt (1+a*β^2)
  have hz' : z^2 = 1+a*β^2 := sq_sqrt (by positivity)
  have hp : 0 < z := by unfold z; positivity
  let x := a*β/z
  have hx : 0 < x := by unfold x; positivity
  have he : x^2 + a*(1/z)^2 = a := by
    unfold x
    field_simp
    nlinarith
  have hl : x^2 < a := by linarith [show 0 < a*(1/z)^2 by positivity]
  have hs : ψ x < 1 := by
    by_contra! h
    obtain ⟨y,⟨hy,hy'⟩,he'⟩ := intermediate_value_Icc hx.le hc.continuousOn
      (show 1 ∈ Icc (ψ 0) (ψ x) from ⟨by rw [hz];norm_num,h⟩)
    have h' := hq y hy
    rw [he'] at h'
    nlinarith
  have hs' : 1/z ≤ 1-ψ x := by
    apply le_of_sq_le_sq _ (sub_nonneg.mpr hs.le)
    apply (mul_le_mul_iff_right₀ ha).mp
    linarith [hq x hx.le]
  have he' : β*x + 1/z = z := by
    unfold x
    field_simp
    nlinarith
  change z-1 ≤ m
  linarith [hm x]

theorem event_bound (h : G.bounded B) (hc : 0 < c) (hc' : c < 1)
    (hq : ∀ x ≥ 0, 2*c*G.excess 0 x ≤ (1-c)*x^2 + c*(G.excess 0 x)^2)
    (A : Set Sample) (hβ : 0 < G.sample.real A) :
    sqrt (1+c*(G.sample.real A)^2/(1-c))-1 ≤ ∫ w in A, G.M w ∂G.sample := by
  rw [mul_div_right_comm]
  refine optimize (div_pos hc (sub_pos.mpr hc')) hβ (continuous_excess h) ?_ ?_
    (excess_lower h A)
  · rw [excess_zero]
    have he (w : Sample) : pos (0-G.M w) = 0 :=
      max_eq_right (sub_nonpos.mpr (G.M_nonneg w))
    simp only [he,integral_zero]
  · intro x hx
    have hp := sub_pos.mpr hc'
    field_simp
    linarith only [hq x hx]

end Sharp.PS.Moment
