module

public import ProphetSecretary.Proofs.Windows.VariationEndpoint

/-! **win:variation** (win.tex, lines 684–805).

Use the paper's backward iteration, comparison with the individual window,
and cancellation for ordered paths. To justify differentiation in the
terminal time, take scaled differences of the integral equations. The
cancellation gives a uniform Lipschitz bound and therefore a subsequence
with a limit solving the linearized system. At points of differentiability
of the scalar contribution that subsequence suffices to identify its derivative.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Variation
open Percentile

variable {ρ G w z : Fn} {M t c a b x y : ℝ} {u v : Cut}

variable {f : ℝ → Cut} {p : Weights} {g : ℝ}

lemma H_deriv (hp : p.valid g) : ∀ᵐ y : ℝ, y ∈ unit → HasDerivAt p.H (p.W y) y := by
  filter_upwards [(W_int hp).ae_hasDerivAt_integral] with y hy hy'
  rw [uIcc_of_le zero_le_one] at hy
  exact hy hy' 0 (left_mem_Icc.mpr zero_le_one)

lemma FamilyState.derivative (s : FamilyState ρ G f) (d : Data ρ G M) (hρ : IsTail ρ)
    (hp : p.valid g) {K : NNReal} (hG : LipschitzOnWith K G unit)
    (ht : t ∈ Ioo (0:ℝ) 1) (hr : ContinuousAt ρ t)
    (hd : DifferentiableAt ℝ (contribution p ρ f) t) :
    ∃ φ, (f t).variational ρ G t φ ∧
      HasDerivAt (contribution p ρ f) (ρ t * (p.H ((f t).Y t) - G ((f t).Y t) *
        ∫ x in (0:ℝ)..t, ρ x * p.W ((f t).Y x) * φ ((f t).Y x))) t := by
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨B,_,hb,hl⟩ := exists_seq_strictAnti_tendsto' ht.2
  choose k V hk hkb hkm hpair he using fun n =>
    s.interior_change d hρ hp ht' ⟨ht.1.le.trans (hb n).1.le,(hb n).2.le⟩ (hb n).1
  have perturb : Perturbation ρ G M t (f t) k V := by
    refine ⟨hk,hkm,hpair,squeeze_zero (fun n => (hk n).le) hkb ?_⟩
    have H := (hl.sub (tendsto_const_nhds (x := t))).mul_const M
    rwa [sub_self,zero_mul] at H
  obtain ⟨j,D,hj,h⟩ := perturb.extract d hρ
  obtain ⟨φ,hφ,hD⟩ := (h.linearized d hρ hG).phi h.state d
  refine ⟨φ,hφ,?_⟩
  obtain ⟨L,hL⟩ := H_lip hp
  have h₁ := (s.endpoint d hρ hL ht' hr hb hl).comp hj.tendsto_atTop
  have h₂ := (s.endpoint d hρ hG ht' hr hb hl).comp hj.tendsto_atTop
  have h₃ := h.integral_limit d hρ hL (H_deriv hp) le_rfl ht.1.le le_rfl
  have hQ := h₁.sub (h₂.mul h₃)
  have hc : Tendsto (B ∘ j) atTop (𝓝[≠] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hl.comp hj.tendsto_atTop,
      Eventually.of_forall fun n => (hb (j n)).1.ne'⟩
  have eq := tendsto_nhds_unique (hd.hasDerivAt.tendsto_slope.comp hc)
    (hQ.congr' (f₂ := slope (contribution p ρ f) t ∘ (B ∘ j))
      (Eventually.of_forall fun n => by
        simp only [Function.comp_apply,slope_def_field]
        exact (he (j n)).symm))
  have eint : (∫ x in (0:ℝ)..t, integrand ρ p.W (f t) D x) =
      ∫ x in (0:ℝ)..t, ρ x * p.W ((f t).Y x) * φ ((f t).Y x) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1.le]
    intro x hx
    dsimp [integrand]
    rw [hD hx]
    rfl
  rw [eint] at eq
  convert hd.hasDerivAt using 1
  rw [eq]
  ring

lemma FamilyState.ae_derivative (s : FamilyState ρ G f) (d : Data ρ G M) (hρ : IsTail ρ)
    (hp : p.valid g) {K : NNReal} (hG : LipschitzOnWith K G unit) :
    ∀ᵐ t ∂uniform, ∃ φ, (f t).variational ρ G t φ ∧
      HasDerivAt (contribution p ρ f) (ρ t * (p.H ((f t).Y t) - G ((f t).Y t) *
        ∫ x in (0:ℝ)..t, ρ x * p.W ((f t).Y x) * φ ((f t).Y x))) t := by
  have hr : ∀ᵐ t : ℝ, ContinuousAt ρ t :=
    ae_iff.mpr (d.anti.countable_not_continuousAt.measure_zero _)
  have hd := (s.cost_AC d hρ hp).ae_differentiableAt
  rw [uIcc_of_le zero_le_one] at hd
  rw [uniform, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hr,hd] with t ht ht' h
  exact s.derivative d hρ hp hG h ht (ht' (Ioo_subset_Icc_self h))

end Sharp.Windows.Variation
