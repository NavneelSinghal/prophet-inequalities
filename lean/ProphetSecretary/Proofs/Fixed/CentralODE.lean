module

public import ProphetSecretary.Proofs.Fixed.CentralBasic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Comparing the two affine prices with the optimal prices of the reference stream. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.Central
open Loss

variable {F : Reduction} {ν : Law}

/-- Removing the positive part in the stream payoff gives the affine drift. -/
private theorem affine_drift (h : F.base) (hν : F.referenceLaw ν) (x : ℝ) :
    1 - F.l*x ≤ drift F ν x := by
  have : IsFiniteMeasure ν := ⟨hν.1⟩
  obtain ⟨B,hB⟩ := hν.2.2.1
  have hi : Integrable (fun y => y-F.d) ν := by
    refine (drift_int hν 0).congr ?_
    filter_upwards [hB] with y hy
    simp only [pos, mul_zero, sub_zero, max_eq_left (sub_nonneg.mpr hy.1)]
  have he : (∫ y, y-F.d-F.G*x ∂ν) ≤ ∫ y, pos (y-F.d-F.G*x) ∂ν :=
    integral_mono (hi.sub (integrable_const _)) (drift_int hν x) fun _ => le_max_left _ _
  rw [integral_sub hi (integrable_const _), integral_const, smul_eq_mul, hν.2.1] at he
  rw [drift, le_div_iff₀ (scale_pos h)]
  linarith only [he,hν.2.2.2.1]

/-- Comparison using the integrating factor exp(l s). -/
private theorem compare {l : ℝ} {f g : Fn}
    (hf : ContinuousOn f unit) (hg : ContinuousOn g unit) (hz : f 0 = g 0)
    (hd : ∀ s ∈ Ioo (0:ℝ) 1, ∃ a b, HasDerivAt f a s ∧ HasDerivAt g b s ∧
      a + l*f s ≤ b + l*g s) :
    ∀ s ∈ unit, f s ≤ g s := by
  let w := fun s => exp (l*s) * (g s - f s)
  have hc : ContinuousOn w unit :=
    (continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)).mul (hg.sub hf)
  have hp (s : ℝ) (hs : s ∈ interior unit) :
      ∃ d, HasDerivAt w d s ∧ 0 ≤ d := by
    rw [unit,interior_Icc] at hs
    obtain ⟨a,b,ha,hb,he⟩ := hd s hs
    refine ⟨_, (((hasDerivAt_id' s).const_mul l).exp).fun_mul (hb.sub ha), ?_⟩
    simp only [mul_one]
    linarith only [mul_le_mul_of_nonneg_left he (exp_pos (l*s)).le]
  have hw := monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hc
    (fun s hs => (hp s hs).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun s hs => (hp s hs).choose_spec.1.deriv.ge.trans' (hp s hs).choose_spec.2)
  intro s hs
  have he := hw ⟨le_rfl,zero_le_one⟩ hs hs.1
  simp only [w, hz, sub_self, mul_zero] at he
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right he (exp_pos _))

theorem affine_le (h : F.base) (hν : F.referenceLaw ν) :
    (∀ s ∈ Icc (0:ℝ) 1, (affine F.l F.a).U s ≤ F.plan.U s) ∧
    (∀ s ∈ Icc (0:ℝ) 1, (affine F.l F.a).v s ≤ F.plan.v s) := by
  have hl := Gain.l_pos h
  have ha := h.2.2.2.2.2.2.2.1
  have hp := Copy.stream_prices h hν
  have hv : ∀ s ∈ unit, (affine F.l F.a).v s ≤ F.plan.v s := by
    apply compare (l := F.l) (fun s _ =>
      (Linear.v_deriv hl F.a s).continuousAt.continuousWithinAt) hp.spent_cont
    · apply mul_left_cancel₀ (scale_pos h).ne'
      rw [show F.G * F.plan.v 0 = -F.d by linarith only [hp.zero],
        h.2.2.2.2.2.2.2.2.2.1]
      simp only [affine,I,u,zero_sub,neg_mul_neg]
      ring
    · intro s hs
      refine ⟨_,_,Linear.v_deriv hl F.a s,hp.used s hs,?_⟩
      linarith only [affine_drift h hν (F.plan.v s)]
  refine ⟨?_,hv⟩
  have hu : ∀ s ∈ unit, s * (affine F.l F.a).U s ≤ s * F.plan.U s := by
    apply compare (l := F.l) (f := fun s => s * (affine F.l F.a).U s)
      (g := fun s => s * F.plan.U s)
      (continuousOn_id.mul (Linear.U_cont hl ha.1))
      (continuousOn_id.mul hp.pending_cont) (by simp)
    intro s hs
    have hh : HasDerivAt (fun t => t * (affine F.l F.a).U t)
        (s * (1-F.l*(affine F.l F.a).U s) + pos ((affine F.l F.a).v s)) s := by
      apply ((hasDerivAt_id' s).fun_mul (Linear.U_deriv hl ha.1 hs.1)).congr_deriv
      unfold Linear.slope gap
      have := hs.1
      field_simp
      ring
    refine ⟨_,_,hh,hp.pending s hs,?_⟩
    have he : pos ((affine F.l F.a).v s) ≤ pos (F.plan.v s) :=
      max_le_max (hv s (Ioo_subset_Icc_self hs)) le_rfl
    linarith only [he, mul_le_mul_of_nonneg_left (affine_drift h hν (F.plan.U s)) hs.1.le]
  intro s hs
  rcases hs.1.eq_or_lt with rfl | hs'
  · simp [affine,hν.2.2.2.2.1]
  · exact le_of_mul_le_mul_left (hu s hs) hs'

end Sharp.Fixed.Central
