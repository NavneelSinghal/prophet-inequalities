module

public import ProphetSecretary.Proofs.Windows.VariationResponse
public import Mathlib.Analysis.Convex.Deriv

/-! Transport the response from winning probability x to the coordinate y = Y(x). -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Variation
open Percentile

variable {ρ G w z : Fn} {M t c a b x y : ℝ} {u v : Cut}

lemma Linearized.phi {D L : Fn} (h : Linearized ρ G t u D L)
    (s : State ρ G t 0 u) (d : Data ρ G M) :
    ∃ φ, u.variational ρ G t φ ∧ EqOn D (φ ∘ u.Y) (Icc 0 t) := by
  let I := Icc 0 (u.Y t)
  let l := L ∘ u.inverse t
  let m := l ∘ stop (u.Y t)
  have ht := s.slope.time.1
  have ht' := right_mem_Icc.mpr ht
  have hy := (s.maps ht').1
  have hl : ContinuousOn l I := h.cont.comp (s.inv_cont d) fun _ hx => (s.inv_spec d hx).1
  have hm : Continuous m := hl.comp_continuous (stop_cont _) (stop_mem hy)
  have eq (z) (hz : z ∈ I) : m z = L (u.inverse t z) := congrArg l (stop_eq hz)
  have hm' (x) (hx : x ∈ Icc 0 t) : m (u.Y x) = L x := by
    rw [eq _ ⟨(s.maps hx).1,(s.strict d).monotoneOn hx ht' hx.2⟩,s.left_inv d hx]
  have low (z) (hz : z ∈ I) : 1 ≤ m z := by
    rw [eq z hz, ← h.terminal]
    have hinv := (s.inv_spec d hz).1
    exact h.anti hinv ht' hinv.2
  have dm (z) : HasDerivAt (prim m) (m z) z :=
    intervalIntegral.integral_hasDerivAt_right (hm.intervalIntegrable _ _)
      hm.stronglyMeasurable.stronglyMeasurableAtFilter hm.continuousAt
  have de : deriv (prim m) = m := funext fun z => (dm z).deriv
  have hD : EqOn D (prim m ∘ u.Y) (Icc 0 t) := by
    intro x hx
    have hu : uIcc 0 x ⊆ Icc 0 t := by
      rw [uIcc_of_le hx.1]
      exact Icc_subset_Icc le_rfl hx.2
    have sub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (g := m) (f' := u.w) (s.cont.mono hu) (by
        rw [min_eq_left hx.1,max_eq_right hx.1]
        exact fun _ hz => s.Y_deriv d ⟨hz.1,hz.2.trans_le hx.2⟩) (by
        rw [min_eq_left hx.1,max_eq_right hx.1]
        exact fun _ hz => (s.pos ⟨hz.1.le,hz.2.le.trans hx.2⟩).le)
    rw [s.zero] at sub
    rw [h.primitive x hx,Function.comp_apply,prim,← sub]
    apply intervalIntegral.integral_congr
    exact fun z hz => congrArg (· * u.w z) (hm' z (hu hz)).symm
  refine ⟨prim m, ⟨?_,?_,?_,?_,?_⟩, hD⟩
  · simp [prim]
  · have H := dm (u.Y t)
    rw [hm' t ht', h.terminal] at H
    exact H.hasDerivWithinAt
  · apply AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
      (fun z _ => (dm z).continuousAt.continuousWithinAt)
      (fun z _ => (dm z).differentiableAt.differentiableWithinAt)
    rw [de]
    apply AntitoneOn.mono _ interior_subset
    intro x hx y hy hxy
    rw [eq _ hx,eq _ hy]
    exact h.anti (s.inv_spec d hx).1 (s.inv_spec d hy).1 (s.inv_mono d hx hy hxy)
  · intro y hy'
    have h₁ := intervalIntegral.integral_mono_on hy'.1 (intervalIntegrable_const (c := (1:ℝ)))
      (hm.intervalIntegrable (μ := volume) _ _) (fun z hz => low z ⟨hz.1,hz.2.trans hy'.2⟩)
    simpa [prim] using h₁
  · have hint : ∀ᵐ y ∂volume.restrict I, y ∈ Ioo 0 (u.Y t) := by
      rw [show I = _ from rfl, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [s.push d h.derivative,hint] with y hd hy'
    have hy'' := Ioo_subset_Icc_self hy'
    have hx := (s.inv_spec d hy'').1
    have H := hd.comp y (s.inv_deriv d hy')
    rw [integrand,hD hx,Function.comp_apply,(s.inv_spec d hy'').2,← div_eq_mul_inv] at H
    dsimp only
    rw [de]
    apply H.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hy'.1 hy'.2] with z hz
    exact eq z hz

end Sharp.Windows.Variation
