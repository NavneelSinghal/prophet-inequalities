module

public import ProphetSecretary.Proofs.Windows.SingleExcess

/-! **win:single** (win.tex, lines 806–866).

Keep the first-order linearized equations in score coordinates, before
the change of variables to φ in win:variation. This provides the absolute
continuity needed to integrate the Wronskian inequality. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Single
open Percentile Variation

variable {ρ G w z : Fn} {M t c a b x y : ℝ} {u v : Cut}

variable {D L : Fn} {p : Weights} {g Y : ℝ}

variable {f : ℝ → Cut}

lemma family (d : Data ρ G M) (hρ : IsTail ρ)
    (hu : ∀ t ∈ unit, (f t).solves ρ G t) : FamilyState ρ G f := by
  obtain ⟨v,hv⟩ := d.family
  refine ⟨fun t ht => d.state ht (hu t ht),?_⟩
  intro t ht z hz h x hx
  rw [(hv.unique d hρ ht (hu t ht)).2 hx]
  exact hv.dom t ht z hz h x hx

lemma joint {k : ℕ → ℝ} {V : ℕ → Cut} (h : Response ρ G M t u k V D)
    (d : Data ρ G M) (hρ : IsTail ρ) {κ : NNReal} (hG : LipschitzOnWith κ G unit) :
    Joint ρ G M t u D (adj ρ G t u D) := by
  have ht := h.state.slope.time.1
  have hi : IntervalIntegrable (integrand ρ (deriv G) u D) volume 0 t :=
    dominated_int ht (h.scaled_int d d.cont) (fun n _ => h.scaled_bound d hρ hG n)
      (h.scaled_limit d (lip_deriv hG))
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => (1:ℝ)) 0 t :=
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  exact ⟨⟨d,h.state⟩,h.linearized d hρ hG,
    hc.add (hi.absolutelyContinuousOnInterval_intervalIntegral (c := t) (by simp)),⟨_,hG⟩⟩

lemma derivative (s : FamilyState ρ G f) (d : Data ρ G M) (hρ : IsTail ρ)
    (hp : p.valid g) {κ : NNReal} (hG : LipschitzOnWith κ G unit)
    (ht : t ∈ Ioo (0:ℝ) 1) (hr : ContinuousAt ρ t)
    (hd : DifferentiableAt ℝ (contribution p ρ f) t) :
    ∃ D L, Joint ρ G M t (f t) D L ∧ deriv (contribution p ρ f) t =
      ρ t * (p.H ((f t).Y t) - G ((f t).Y t) *
        ∫ x in (0:ℝ)..t, integrand ρ p.W (f t) D x) := by
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨B,_,hb,hl⟩ := exists_seq_strictAnti_tendsto' ht.2
  choose k V hk hkb hkm hpair he using fun n =>
    s.interior_change d hρ hp ht' ⟨ht.1.le.trans (hb n).1.le,(hb n).2.le⟩ (hb n).1
  have perturb : Perturbation ρ G M t (f t) k V := by
    refine ⟨hk,hkm,hpair,squeeze_zero (fun n => (hk n).le) hkb ?_⟩
    have H := (hl.sub (tendsto_const_nhds (x := t))).mul_const M
    rwa [sub_self,zero_mul] at H
  obtain ⟨j,D,hj,h⟩ := perturb.extract d hρ
  refine ⟨D,_,joint h d hρ hG,?_⟩
  obtain ⟨L,hL⟩ := H_lip hp
  have h₁ := (s.endpoint d hρ hL ht' hr hb hl).comp hj.tendsto_atTop
  have h₂ := (s.endpoint d hρ hG ht' hr hb hl).comp hj.tendsto_atTop
  have h₃ := h.integral_limit d hρ hL (H_deriv hp) le_rfl ht.1.le le_rfl
  have hQ := h₁.sub (h₂.mul h₃)
  have hc : Tendsto (B ∘ j) atTop (𝓝[≠] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hl.comp hj.tendsto_atTop,
      Eventually.of_forall fun n => (hb (j n)).1.ne'⟩
  rw [mul_sub,← mul_assoc]
  exact tendsto_nhds_unique (hd.hasDerivAt.tendsto_slope.comp hc)
    (hQ.congr' (f₂ := slope (contribution p ρ f) t ∘ (B ∘ j))
      (Eventually.of_forall fun n => by
        simp only [Function.comp_apply,slope_def_field]
        exact (he (j n)).symm))

lemma single {n : ℕ} (A : System n) (ha : A.base) (i : Fin n)
    (hp : p.valid A.g) (hb : p.between A.g A.F) (θ : ℝ) (hθ : θ ∈ unit)
    (hu : ∀ t ∈ unit, (f t).solves (A.ρ i) (p.interp A.F θ) t) :
    (∀ t ∈ unit, feasible p A.g t (A.ρ i t) ((f t).Y t)) ∧
    ∀ᵐ t ∂uniform, deriv (contribution p (A.ρ i) f) t ≤
      contributionBound p (A.ρ i) t ((f t).Y t) := by
  have d := interp_data ha i hp hb hθ
  have hρ := is_tail ha i
  have s := family d hρ hu
  have hl (z) (hz : z ∈ unit) : A.g ≤ p.L z ∧ p.L z ≤ p.interp A.F θ z :=
    ⟨(hb z hz).1,le_add_of_nonneg_right (mul_nonneg hθ.1 (sub_nonneg.mpr (hb _ hz).2.1))⟩
  constructor
  · intro t ht
    have ht' := s.state t ht
    have H : Slice (A.ρ i) (p.interp A.F θ) (A.F 0) t (f t) := ⟨d,ht'⟩
    exact H.feasible_of_le hp.1.1 (fun _ hz => (hl _ hz).2)
      (cut_bounds ha i hp hb hθ ht' (s.dom t ht) (left_mem_Icc.mpr ht.1)).1.1
  · obtain ⟨κ,hG⟩ := interp_lipschitz ha hp θ
    have hr : ∀ᵐ t : ℝ, ContinuousAt (A.ρ i) t :=
      ae_iff.mpr (d.anti.countable_not_continuousAt.measure_zero _)
    have hd := (s.cost_AC d hρ hp).ae_differentiableAt
    rw [uIcc_of_le zero_le_one] at hd
    rw [uniform, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hr,hd] with t ht ht' h
    have ht'' := Ioo_subset_Icc_self h
    obtain ⟨D,L,j,e⟩ := derivative s d hρ hp hG h ht (ht' ht'')
    rw [e]
    exact j.comparison hp ha.2.2.1 hl (fun _ hx =>
      (cut_bounds ha i hp hb hθ (s.state t ht'') (s.dom t ht'') hx).2)

end Sharp.Windows.Single
