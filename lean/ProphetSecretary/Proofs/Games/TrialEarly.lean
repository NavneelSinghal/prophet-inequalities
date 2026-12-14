module

public import ProphetSecretary.Proofs.Games.Trial

/-! A test clock before the first observation. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Trial
open Flow Next

private theorem after_meas (G : Game) :
    MeasurableSet {z : Draw × ℝ | z.1 ∈ afterLabels G z.2 ×ˢ afterBatch z.2} := by
  simp only [mem_prod, afterLabels, afterBatch, mem_ofPred_eq, cloud, forall_mem_image]
  refine measurableSet_setOfPred.mpr (Measurable.and ?_ ?_)
  · refine Measurable.forall fun i => Measurable.imp measurable_const ?_
    exact measurableSet_setOfPred.mp (measurableSet_lt measurable_snd
      ((measurable_pi_apply i).comp measurable_fst.fst).fst)
  · refine Measurable.forall fun i => Measurable.imp ?_ ?_
    · exact measurableSet_setOfPred.mp (measurableSet_lt measurable_const measurable_fst.snd.fst)
    · exact measurableSet_setOfPred.mp (measurableSet_lt measurable_snd
        ((measurable_pi_apply i).comp measurable_fst.snd.snd).fst)

private theorem after_prob {G : Game} {B t : ℝ} (h : regular G B) (ha : G.active.Finite)
    (ht : t ∈ Ioo 0 1) :
    (Next.law G).real (afterLabels G t ×ˢ afterBatch t) =
      (1-t)^G.active.ncard * Real.exp (-(G.ν.real univ)*t) := by
  have hv := h.2.2.2.1
  have : IsFiniteMeasure (future G t).ν := ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv⟩
  have : ∀ i, IsProbabilityMeasure ((future G t).clocks i) := Game.clocks_prob (G := G) h.1
  have : IsProbabilityMeasure (Next.law (future G t)) := by unfold Next.law; infer_instance
  have he := after_density h.1 ha hv (e := (t,0,0)) ⟨ht.1.le,ht.2⟩ (fun _ => 1) measurable_const
  rw [onAfter, setLIntegral_one, lintegral_one, measure_univ, mul_one] at he
  rw [measureReal_def,he,ENNReal.toReal_ofReal (mul_nonneg
    (pow_nonneg (sub_nonneg.mpr ht.2.le) _) (exp_pos _).le)]

/-- Ties with the independent test clock have measure zero for each
finite draw. After exchanging integrals, apply the first observation
density to the constant test one. -/
theorem early_mean {G : Game} {B : ℝ} (h : regular G B) (ha : G.active.Finite)
    {g : ℝ → ℝ} (hg : Measurable g) {K : ℝ} (hk : ∀ t ∈ Ioc (0:ℝ) 1, |g t| ≤ K) :
    (∫ w, ∫ t, if ∀ e ∈ offers G w, t ≤ e.1 then g t else 0 ∂uniform ∂Next.law G) =
      ∫ t, ((1-t)^G.active.ncard * Real.exp (-(G.ν.real univ)*t)) * g t ∂uniform := by
  have := law_prob h.1 h.2.2.2.1
  have : NullSingletonClass uniform := by unfold uniform; infer_instance
  have hu : ∀ᵐ t ∂uniform, t ∈ Ioo (0:ℝ) 1 := by
    rw [uniform, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  let F (z : Draw × ℝ) := if z.1 ∈ afterLabels G z.2 ×ˢ afterBatch z.2 then g z.2 else 0
  have hi : Integrable F ((Next.law G).prod uniform) := by
    refine Integrable.of_bound (Measurable.ite (after_meas G)
      (hg.comp measurable_snd) measurable_const).aestronglyMeasurable K ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hu] with z hz
    have hh := hk z.2 ⟨hz.1,hz.2.le⟩
    simp only [Real.norm_eq_abs, F]
    split
    · exact hh
    · exact (abs_zero (α := ℝ)).le.trans ((abs_nonneg _).trans hh)
  refine Eq.trans (b := ∫ w, ∫ t, F (w,t) ∂uniform ∂Next.law G) ?_ ?_
  · apply integral_congr_ae
    filter_upwards with w
    have hn : ∀ᵐ t ∂uniform, ∀ e ∈ offers G w, t ≠ e.1 :=
      (ae_ball_iff (offers_finite ha w).countable).mpr fun e _ => uniform.ae_ne e.1
    apply integral_congr_ae
    filter_upwards [hn] with t ht
    have he : (∀ e ∈ offers G w, t ≤ e.1) ↔ w ∈ afterLabels G t ×ˢ afterBatch t := by
      constructor
      · intro hh
        have strict (a) (ha : a ∈ offers G w) := (hh a ha).lt_of_ne (ht a ha)
        exact ⟨fun i hi => strict _ (.inl ⟨i,hi,rfl⟩), fun p hp => strict _ (.inr ⟨p,hp,rfl⟩)⟩
      · rintro ⟨hl,hb⟩ _ (⟨i,hi,rfl⟩|⟨p,hp,rfl⟩)
        · exact (hl i hi).le
        · exact (hb p hp).le
    simp only [F,he]
  · rw [integral_integral_swap hi]
    apply integral_congr_ae
    filter_upwards [hu] with t ht
    have hh := integral_indicator (μ := Next.law G) (f := fun _ => g t)
      ((afterLabels_meas G t).prod (afterBatch_meas t))
    rw [setIntegral_const,after_prob h ha ht,smul_eq_mul] at hh

    simpa only [F, Set.indicator] using hh

end Sharp.PS.Trial
