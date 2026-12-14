module

public import ProphetSecretary.Proofs.Prices.EarlyCostRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The two affine majorants can be integrated using only masses
of intervals. On the lower interval, the maximum contributes its
distance below the top endpoint. On the upper interval we use the
same identity with the endpoint V. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Early
open Game PS Area
variable {E : Normal} {x y : ℝ}

theorem layer (μ : Law) [IsFiniteMeasure μ] {a b d : ℝ} (_ha : a ≤ d)
    (hd : ∀ᵐ y ∂μ.restrict (Ioc a b), d ≤ y) :
    (∫ y in Ioc a b, b-y ∂μ) = ∫ t in Ioc d b, μ.real (Ioc a t) := by
  let f (z : ℝ × ℝ) := ind (z.1 ≤ z.2)
  have hi : Integrable f ((μ.restrict (Ioc a b)).prod (volume.restrict (Ioc d b))) := by
    refine Integrable.of_bound ?_ 1 ?_
    · exact (Measurable.ite (measurableSet_le measurable_fst measurable_snd)
        measurable_const measurable_const).aestronglyMeasurable
    filter_upwards with z
    unfold f ind
    split <;> simp
  have he : (∫ y in Ioc a b, b-y ∂μ) = ∫ y in Ioc a b, ∫ t in Ioc d b, f (y,t) ∂volume ∂μ := by
    apply integral_congr_ae
    filter_upwards [hd,ae_restrict_mem measurableSet_Ioc] with y hy hy'
    have hh : (fun t => f (y,t)) = (Ici y).indicator (1 : ℝ → ℝ) := by
      ext t; simp [f,ind,indicator]
    rw [hh,integral_indicator_one measurableSet_Ici,measureReal_restrict_apply measurableSet_Ici]
    apply Eq.trans _ (measureReal_congr (μ := volume) (s := Ioc y b)
      (t := Ici y ∩ Ioc d b) ?_)
    · rw [Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hy'.2)]
    have hn : ∀ᵐ t : ℝ ∂volume, t ≠ y := by simp [ae_iff]
    filter_upwards [hn] with t ht
    exact ⟨fun h => ⟨h.1.le,hy.trans_lt h.1,h.2⟩,
      fun h => ⟨lt_of_le_of_ne h.1 ht.symm,h.2.2⟩⟩
  rw [he,integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hh : (fun y => f (y,t)) = (Iic t).indicator (1 : ℝ → ℝ) := by
    ext y; simp [f,ind,indicator]
  have he' : Iic t ∩ Ioc a b = Ioc a t :=
    Set.ext fun _ => ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans ht.2⟩⟩
  rw [hh,integral_indicator_one measurableSet_Iic,measureReal_restrict_apply measurableSet_Iic,he']

theorem prefix_int (μ : Law) [IsFiniteMeasure μ] (a b d : ℝ) :
    Integrable (fun t => μ.real (Ioc a t)) (volume.restrict (Ioc d b)) := by
  have hm : Monotone (fun t => μ.real (Ioc a t)) :=
    fun _ _ ht => measureReal_mono (Ioc_subset_Ioc le_rfl ht)
  refine Integrable.of_bound hm.measurable.aestronglyMeasurable (μ.real univ) ?_
  exact .of_forall fun x => by
    rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_mono (subset_univ _)

theorem int_Ioc (μ : Law) [IsFiniteMeasure μ] (a b : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (μ.restrict (Ioc a b)) :=
  hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self

def maxLaw (E : Normal) : Law := E.ordinary.sample.map E.O

theorem maxLaw_prob (h : E.valid) : IsProbabilityMeasure (maxLaw E) := by
  have := sample_prob (obound h)
  exact ⟨by simp [maxLaw,Normal.O,Measure.map_apply E.ordinary.measurable_M]⟩

theorem maxLaw_Ioc (h : E.valid) (hxy : x ≤ y) :
    (maxLaw E).real (Ioc x y) = E.F y - E.F x := by
  have := maxLaw_prob h
  have hI : Ioc x y = Iic y \ Iic x := by ext t; simp [and_comm]
  rw [hI,measureReal_sdiff (Iic_subset_Iic.mpr hxy) measurableSet_Iic]
  simp only [maxLaw,Normal.O,measureReal_def,Measure.map_apply E.ordinary.measurable_M measurableSet_Iic]
  rfl

theorem area_prefix (h : E.valid) (hb : E.d < top E) :
    (data E).I = c * ∫ t in Ioc E.d (top E), (maxLaw E).real (Ioc 0 t) := by
  have := maxLaw_prob h
  have he : ∀ᵐ y ∂(maxLaw E).restrict (Ioc 0 (top E)), E.d ≤ y := by
    have hg : ∀ᵐ y ∂maxLaw E, y = 0 ∨ E.a ≤ y :=
      (ae_map_iff E.ordinary.measurable_M.aemeasurable (by measurability)).mpr (ordinary_gap h)
    filter_upwards [ae_restrict_of_ae hg,ae_restrict_mem measurableSet_Ioc] with y hy hy'
    exact (d_lt h).le.trans (hy.resolve_left hy'.1.ne')
  rw [area_weighted h hb,← layer _ (d_pos h).le he,maxLaw,Normal.O,
    setIntegral_map (f := fun y => top E-y) measurableSet_Ioc (by fun_prop)
      E.ordinary.measurable_M.aemeasurable,← integral_indicator (E.ordinary.measurable_M measurableSet_Ioc)]
  apply congrArg (c * ·)
  apply integral_congr_ae
  filter_upwards with w
  unfold ind indicator
  simp


theorem low_prefix (h : E.valid) (hx : x ∈ Ioc E.d (top E)) :
    E.ordinary.intensity.real (Ioc 0 (top E)) - E.ordinary.intensity.real (Ioc 0 x) +
      (maxLaw E).real (Ioc 0 x) ≤ (data E).l - (data E).lb := by
  have := intensity_finite h
  have hx₀ := (d_pos h).trans hx.1
  have hs : Ioc 0 (top E) \ Ioc 0 x = Ioc x (top E) := by
    ext t
    exact ⟨fun ht => ⟨lt_of_not_ge fun hl => ht.2 ⟨ht.1.1,hl⟩,ht.1.2⟩,
      fun ht => ⟨⟨hx₀.trans ht.1,ht.2⟩,fun hh => ht.1.not_ge hh.2⟩⟩
  rw [← measureReal_sdiff (Ioc_subset_Ioc le_rfl hx.2) measurableSet_Ioc,hs,
    maxLaw_Ioc h hx₀.le,F_zero,log_lb h]
  have hq := (q_range h).1
  have hp := F_pos h hx₀.le
  have hl := log_le_sub_one_of_pos (div_pos hq hp)
  rw [log_div hq.ne' hp.ne'] at hl
  have hu : E.q / E.F x ≤ E.q + 1 - E.F x := by
    rw [div_le_iff₀ hp]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (F_le h x))
      (sub_nonneg.mpr ((F_zero E).symm.le.trans (F_mono h hx₀.le)))]
  change _ ≤ -log E.q - _
  linarith only [intensity_le_log h hx₀.le hx.2,hl,hu]

theorem high_prefix (h : E.valid) (hb : E.d < top E) (hx : top E ≤ x) :
    (1-(data E).z) * E.ordinary.intensity.real (Ioc (top E) x) ≤
      (maxLaw E).real (Ioc (top E) x) := by
  have hb₀ := ((d_pos h).trans hb).le
  have hp := F_pos h hb₀
  have hq := F_pos h (hb₀.trans hx)
  rw [z_eq h,sub_sub_cancel,maxLaw_Ioc h hx]
  have hl := log_le_sub_one_of_pos (div_pos hq hp)
  rw [log_div hq.ne' hp.ne'] at hl
  refine (mul_le_mul_of_nonneg_left ((intensity_le_log h hb₀ hx).trans hl) hp.le).trans_eq ?_
  field_simp

theorem low_average (h : E.valid) (hb : E.d < top E) :
    (∫ y in Ioc 0 (top E), (y-E.d)/(top E-E.d) ∂E.ordinary.intensity) ≤
      (data E).l - (data E).lb - (data E).I/(c*(top E-E.d)) := by
  have := intensity_finite h
  have := maxLaw_prob h
  let μ := E.ordinary.intensity
  let b := top E
  let D := b-E.d
  have hD : 0 < D := sub_pos.mpr hb
  have hi := prefix_int μ 0 b E.d
  have hj := prefix_int (maxLaw E) 0 b E.d
  have hle := integral_mono_ae (((integrable_const (μ.real (Ioc 0 b))).sub hi).add hj)
    (integrable_const ((data E).l-(data E).lb))
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht => low_prefix h ht)
  have he := layer μ (d_pos h).le (b := b) (ae_restrict_of_ae ((intensity_range h).mono
    fun _ hy => hy.1))
  rw [integral_add' ((integrable_const _).sub hi) hj,integral_sub' (integrable_const _) hi,
    ← he, setIntegral_const,setIntegral_const,Real.volume_real_Ioc,max_eq_left hD.le,
    smul_eq_mul,smul_eq_mul] at hle
  have ht : (∫ y in Ioc 0 b, y-E.d ∂μ) = D * μ.real (Ioc 0 b) - ∫ y in Ioc 0 b, b-y ∂μ := by
    rw [show (fun y => y-E.d) = fun y => D - (b-y) by funext y; unfold D; ring,
      integral_sub (integrable_const _) (int_Ioc μ _ _ (by fun_prop)),
      setIntegral_const,smul_eq_mul,mul_comm]
  rw [area_prefix h hb,integral_div,ht]
  rw [mul_div_mul_left _ _ c_pos.ne',le_sub_iff_add_le,← add_div,div_le_iff₀ hD,mul_comm ((data E).l - (data E).lb)]
  exact hle

theorem high_average (h : E.valid) (hb : E.d < top E) :
    (1-(data E).z) * (∫ y in Ioc (top E) E.G.V, E.G.V-y ∂E.ordinary.intensity) ≤
      ∫ y in Ioc (top E) E.G.V, E.G.V-y ∂maxLaw E := by
  have := intensity_finite h
  have := maxLaw_prob h
  have hr {μ : Law} : ∀ᵐ y ∂μ.restrict (Ioc (top E) E.G.V), top E ≤ y :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hy => hy.1.le
  rw [layer _ le_rfl hr,layer (maxLaw E) le_rfl hr,← integral_const_mul]
  exact integral_mono_ae ((prefix_int _ _ _ _).const_mul _) (prefix_int _ _ _ _)
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht => high_prefix h hb ht.1.le)

end Sharp.Prices.Early
