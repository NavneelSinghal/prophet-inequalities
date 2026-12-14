module

public import ProphetSecretary.Proofs.Games.CompactSum

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Compact
open Game
variable {G : Game} {B x b u : ℝ} {F : Game} {j : ℕ} {μ : Law}

open Flow
variable {ν : Law} {v : ℝ}

theorem gain_layer [IsFiniteMeasure μ] (hb : ∀ᵐ x ∂μ, x ≤ 1) (hv : 0 ≤ v) :
    gain μ v = ∫ t in Ioc (0:ℝ) 1, (Ioi v).indicator (fun z => μ.real (Ioi z)) t := by
  let f (z : ℝ × ℝ) : ℝ := ind (v < z.2 ∧ z.2 < z.1)
  have hi : Integrable f (μ.prod (volume.restrict (Ioc 0 1))) := by
    refine Integrable.of_bound ?_ 1 ?_
    · exact (Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst)) measurable_const
          measurable_const).aestronglyMeasurable
    · filter_upwards with z
      unfold f ind
      split <;> simp
  have he : gain μ v = ∫ x, ∫ t in Ioc (0:ℝ) 1, f (x,t) ∂volume ∂μ := by
    apply integral_congr_ae
    filter_upwards [hb] with x hx
    have hh : (fun t => f (x,t)) = (Ioo v x).indicator (1 : ℝ → ℝ) := by
      ext t; simp [f,ind,indicator]
    rw [hh,integral_indicator_one measurableSet_Ioo,measureReal_restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr (show Ioo v x ⊆ Ioc (0:ℝ) 1 from fun _ ht =>
        ⟨hv.trans_lt ht.1,ht.2.le.trans hx⟩),Real.volume_real_Ioo]
    rfl
  rw [he,integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : v < t
  · have hh : (fun x => f (x,t)) = (Ioi t).indicator (1 : ℝ → ℝ) := by
      ext x; simp [f,ind,ht,indicator]
    rw [hh,integral_indicator_one measurableSet_Ioi,indicator_of_mem ht]
  · simp [indicator,ht,f,ind]

theorem measurable_tail (μ : Law) [IsFiniteMeasure μ] :
    Measurable (fun x => μ.real (Ioi x)) :=
  Antitone.measurable (show Antitone (fun x => μ.real (Ioi x)) from
    fun _ _ he => measureReal_mono (Ioi_subset_Ioi he))

theorem integrable_tail (μ : Law) [IsFiniteMeasure μ] :
    Integrable (fun x => μ.real (Ioi x)) (volume.restrict (Ioc (0:ℝ) 1)) := by
  refine Integrable.of_bound (measurable_tail μ).aestronglyMeasurable (μ.real univ) ?_
  exact .of_forall fun x => by
    rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_mono (subset_univ _)


def deficit (μ ν : Law) (t : ℝ) := max (μ.real (Ioi t) - ν.real (Ioi t)) 0

theorem gain_le [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hm : ∀ᵐ x ∂μ, x ≤ 1)
    (hn : ∀ᵐ x ∂ν, x ≤ 1) (hv : 0 ≤ v) :
    gain μ v ≤ gain ν v + ∫ t in Ioc (0:ℝ) 1, deficit μ ν t := by
  have hd : Integrable (deficit μ ν) (volume.restrict (Ioc 0 1)) :=
    ((integrable_tail μ).sub (integrable_tail ν)).sup (integrable_const (0:ℝ))
  have hi := (integrable_tail ν).indicator (measurableSet_Ioi (a:=v))
  rw [gain_layer hm hv,gain_layer hn hv,← integral_add hi hd]
  refine integral_mono ((integrable_tail μ).indicator measurableSet_Ioi) (hi.add hd) ?_
  intro t
  by_cases ht : v < t
  · simp only [indicator_of_mem (show t ∈ Ioi v from ht)]
    exact sub_le_iff_le_add'.mp (le_max_left _ _)
  · simp [indicator,ht,deficit]

theorem gain_eventually [IsFiniteMeasure μ] {σ : ℕ → Law} [∀ n, IsFiniteMeasure (σ n)]
    (hm : ∀ᵐ x ∂μ, x ≤ 1) (hn : ∀ n, ∀ᵐ x ∂σ n, x ≤ 1)
    (ht : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), ∃ y : ℝ, μ.real (Ioi x) ≤ y ∧
      Tendsto (fun n => (σ n).real (Ioi x)) atTop (𝓝 y)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v ≥ 0, gain μ v ≤ gain (σ n) v + ε := by
  have hd : Tendsto (fun n => ∫ t in Ioc (0:ℝ) 1, deficit μ (σ n) t)
      atTop (𝓝 (∫ _ in Ioc (0:ℝ) 1, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => μ.real (Ioi x))
      (fun n => (((measurable_tail μ).sub (measurable_tail (σ n))).sup
        measurable_const).aestronglyMeasurable) (integrable_tail μ) ?_ ?_
    · intro n
      filter_upwards with t
      rw [Real.norm_of_nonneg (show 0 ≤ deficit μ (σ n) t from le_max_right _ _)]
      exact max_le (sub_le_self _ measureReal_nonneg) measureReal_nonneg
    · filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) ht] with x hx
      obtain ⟨y,hy,hl⟩ := hx
      simpa only [deficit,max_eq_right (sub_nonpos.mpr hy)] using
        (tendsto_const_nhds (x:=μ.real (Ioi x)) |>.sub hl).max
          (tendsto_const_nhds (x:=(0:ℝ)))
  rw [integral_zero] at hd
  filter_upwards [hd.eventually_lt_const he] with n hh v hv
  exact (gain_le hm (hn n) hv).trans (add_le_add le_rfl hh.le)

end Sharp.PS.Compact
