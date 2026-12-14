module

public import ProphetSecretary.Proofs.Prices.ApproxData
public import ProphetSecretary.Proofs.Prices.ApproxFailure
import Mathlib.Tactic.Linarith

/-! Weak convergence in ran:slots. At fixed time the coupling controls
both coordinates of the price and failure probability. The function tested
against them is uniformly continuous on a common compact rectangle. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Approx
open Game PS

variable {E : Normal} {G : Game} {B s : ℝ} {S : Set ℕ}

variable {F : Game} {f : ℝ → ℝ} {K : ℝ}

private structure Ready (E : Normal) (G : Game) : Prop where
  bound : G.bounded E.G.V
  pos : positiveMarks G.ν E.G.V
  bonus : G.bonus = 0
  unit : G.J = 1
  zero : (G.sample.map G.M).real (Iic 0) = E.q

private theorem ordinary_zero (E : Normal) :
    (E.ordinary.sample.map E.O).real (Iic 0) = E.q := by
  rw [Normal.O,measureReal_def,Measure.map_apply E.ordinary.measurable_M measurableSet_Iic]
  refine measureReal_congr (.of_forall fun w => ?_)
  exact ⟨fun hw => le_antisymm hw (E.ordinary.M_nonneg w),fun hw => le_of_eq hw⟩

private theorem original (h : E.valid) : Ready E E.ordinary :=
  ⟨ordinary_bound h,positive h,h.1.1.2.1,h.2.1,ordinary_zero E⟩

private theorem finite (h : E.valid) {n : ℕ} (hn : 1 ≤ n)
    (he : (approx E n).sample.map (approx E n).M = E.ordinary.sample.map E.O) :
    Ready E (approx E n) := by
  refine ⟨approx_bound h hn,?_,h.1.1.2.1,h.2.1,by rw [he,ordinary_zero]⟩
  rw [show (approx E n).ν = 0 from rfl]
  simp [positiveMarks]

private def rect (E : Normal) := Icc 0 (E.G.V+1) ×ˢ Icc E.q 1

private def pair (G : Game) (s : ℝ) (w : Sample) := (price G s w,probLeft G s w)

private def test (E : Normal) (f : ℝ → ℝ) (z : ℝ × ℝ) := E.q/z.2 * f z.1

private theorem test_bound (h : E.valid) (hK : ∀ x, |f x| ≤ K)
    {z : ℝ × ℝ} (hz : z ∈ rect E) : ‖test E f z‖ ≤ K := by
  have hq : 0 < E.q := h.2.2.2.2.2.2.2.2.2.2.1.1
  have hd := hq.trans_le hz.2.1
  rw [test,norm_eq_abs,abs_mul,abs_of_nonneg (div_nonneg hq.le hd.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hd).mpr hz.2.1)).trans (hK _)

private theorem pair_mem (hG : Ready E G) (hs : s ∈ Icc (0:ℝ) 1) (w : Sample) :
    pair G s w ∈ rect E := by
  have hf := bounded_subset hG.bound (G.pending w (1-s)) hs
  have hl := wait_le_V hf
  have hu := V_upper hf
  change s*G.J+G.bonus ≤ price G s w at hl
  change price G s w ≤ E.G.V+s*G.J+|G.bonus| at hu
  rw [hG.bonus,hG.unit,mul_one,add_zero] at hl
  rw [hG.bonus,hG.unit,mul_one,abs_zero,add_zero] at hu
  have hq := probLeft_mem hG.bound hG.pos hs w
  rw [hG.zero] at hq
  exact ⟨⟨hs.1.trans hl,hu.trans (add_le_add le_rfl hs.2)⟩,hq⟩

private theorem pair_meas (hG : Ready E G) :
    Measurable (fun z : Sample × ℝ => pair G (max 0 (min 1 z.2)) z.1) :=
  (measurable_price hG.bound hG.bonus).prodMk ((measurable_probLeft hG.bound).comp
    (measurable_fst.prodMk (measurable_const.max (measurable_const.min measurable_snd))))

private theorem fixed_meas (hG : Ready E G) (hs : s ∈ Icc (0:ℝ) 1) :
    Measurable (pair G s) := by
  simpa only [Function.comp_def,min_eq_right hs.2,max_eq_right hs.1] using!
    (pair_meas hG).comp (measurable_prodMk_right (y := s))

private theorem test_meas (E : Normal) (hf : Continuous f) : Measurable (test E f) :=
  (measurable_const.div measurable_snd).mul (hf.measurable.comp measurable_fst)

private def mean (E : Normal) (G : Game) (f : ℝ → ℝ) (s : ℝ) :=
  ∫ w, test E f (pair G s w) ∂G.sample

private theorem mean_bound (h : E.valid) (hG : Ready E G) (hK : ∀ x, |f x| ≤ K)
    (hs : s ∈ Icc (0:ℝ) 1) : ‖mean E G f s‖ ≤ K := by
  have := sample_prob hG.bound
  exact (norm_integral_le_of_norm_le_const (.of_forall fun w => test_bound h hK
    (pair_mem hG hs w))).trans_eq (by rw [probReal_univ,mul_one])

private theorem xi_mean (h : E.valid) (hG : Ready E G) (hf : Continuous f) (hK : ∀ x, |f x| ≤ K) :
    xi G E.q f = ∫ s, mean E G f s ∂uniform ∧ Integrable (mean E G f) uniform := by
  have := sample_prob hG.bound
  let g (z : Sample × ℝ) := test E f (pair G (max 0 (min 1 z.2)) z.1)
  have hi : Integrable g (G.sample.prod uniform) := by
    refine Integrable.of_bound ((test_meas E hf).comp (pair_meas hG)).aestronglyMeasurable K ?_
    exact .of_forall fun z => test_bound h hK
      (pair_mem hG ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩ z.1)
  have hu : ∀ᵐ s ∂uniform, s ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have he : (fun s => ∫ w, g (w,s) ∂G.sample) =ᵐ[uniform] mean E G f := by
    filter_upwards [hu] with s hs
    simp only [g,mean,min_eq_right hs.2,max_eq_right hs.1.le]
  refine ⟨?_,hi.integral_prod_right.congr he⟩
  rw [← integral_congr_ae he,← integral_prod_symm g hi,integral_prod g hi,xi]
  apply integral_congr_ae
  filter_upwards with w
  rw [intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae
  filter_upwards [hu] with s hs
  simp only [g,pair,test,min_eq_right hs.2,max_eq_right hs.1.le]

private def diff (x y : ℝ × ℝ) := |x.1-y.1| + |x.2-y.2|

private theorem modulus (h : E.valid) (hf : Continuous f) (hK : ∀ x, |f x| ≤ K)
    {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ x ∈ rect E, ∀ y ∈ rect E,
    ‖test E f x - test E f y‖ ≤ ε + C * diff x y := by
  have hq : 0 < E.q := h.2.2.2.2.2.2.2.2.2.2.1.1
  have ht : ContinuousOn (test E f) (rect E) :=
    ((continuousOn_const (s := rect E)).div continuous_snd.continuousOn
      (fun z hz => (hq.trans_le hz.2.1).ne')).mul (hf.comp continuous_fst).continuousOn
  have hc : IsCompact (rect E) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous ht) ε hε
  refine ⟨(2*K)/δ,fun x hx y hy => ?_⟩
  have hn := div_nonneg (mul_nonneg zero_le_two ((abs_nonneg _).trans (hK 0))) hδ.le
  rcases lt_or_ge (dist x y) δ with he|he
  · have hd := hu x hx y hy he
    rw [dist_eq_norm] at hd
    exact hd.le.trans (le_add_of_nonneg_right
      (mul_nonneg hn (add_nonneg (abs_nonneg _) (abs_nonneg _))))
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq] at he
  have hle : δ ≤ diff x y :=
    he.trans (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
  refine (norm_sub_le _ _).trans ((add_le_add (test_bound h hK hx) (test_bound h hK hy)).trans ?_)
  rw [← two_mul]
  exact (div_mul_cancel₀ (2*K) hδ.ne').symm.le.trans
    ((mul_le_mul_of_nonneg_left hle hn).trans (le_add_of_nonneg_left hε.le))

private theorem diff_int (hF : Ready E F) (hG : Ready E G) (hs : s ∈ Icc (0:ℝ) 1)
    (μ : Measure (Sample × Sample)) [IsFiniteMeasure μ] :
    Integrable (fun z => diff (pair F s z.1) (pair G s z.2)) μ := by
  have ha : Measurable (fun z : Sample × Sample => pair F s z.1) :=
    (fixed_meas hF hs).comp measurable_fst
  have hb : Measurable (fun z : Sample × Sample => pair G s z.2) :=
    (fixed_meas hG hs).comp measurable_snd
  refine Integrable.of_bound ((continuous_abs.measurable.comp (ha.fst.sub hb.fst)).add
    (continuous_abs.measurable.comp (ha.snd.sub hb.snd))).aestronglyMeasurable ((E.G.V+1)+1) ?_
  have hq : 0 ≤ E.q := measureReal_nonneg
  filter_upwards with z
  have hx := pair_mem hF hs z.1
  have hy := pair_mem hG hs z.2
  rw [norm_of_nonneg (show 0 ≤ diff _ _ from add_nonneg (abs_nonneg _) (abs_nonneg _))]
  exact add_le_add (abs_sub_le_iff.mpr ⟨(sub_le_self _ hy.1.1).trans hx.1.2,
    (sub_le_self _ hx.1.1).trans hy.1.2⟩)
    (abs_sub_le_iff.mpr ⟨(sub_le_self _ (hq.trans hy.2.1)).trans hx.2.2,
      (sub_le_self _ (hq.trans hx.2.1)).trans hy.2.2⟩)

private theorem compare (h : E.valid) (hF : Ready E F) (hG : Ready E G)
    (hs : s ∈ Icc (0:ℝ) 1) (hf : Continuous f) (hK : ∀ x, |f x| ≤ K)
    {ε C : ℝ} (hu : ∀ x ∈ rect E, ∀ y ∈ rect E, ‖test E f x - test E f y‖ ≤ ε + C * diff x y)
    {μ : Measure (Sample × Sample)} (hc : coupling F G μ) :
    dist (mean E F f s) (mean E G f s) ≤ ε + C * pathError F G s μ := by
  have := sample_prob hF.bound
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp (by rw [hc.1]; infer_instance)
  have hp : MeasurePreserving Prod.fst μ F.sample := ⟨measurable_fst,hc.1⟩
  have hq : MeasurePreserving Prod.snd μ G.sample := ⟨measurable_snd,hc.2⟩
  have ha : Measurable (fun w => test E f (pair F s w)) := (test_meas E hf).comp (fixed_meas hF hs)
  have hb : Measurable (fun w => test E f (pair G s w)) := (test_meas E hf).comp (fixed_meas hG hs)
  have ia : Integrable (fun z => test E f (pair F s z.1)) μ :=
    Integrable.of_bound (ha.comp hp.measurable).aestronglyMeasurable K
      (.of_forall fun _ => test_bound h hK (pair_mem hF hs _))
  have ib : Integrable (fun z => test E f (pair G s z.2)) μ :=
    Integrable.of_bound (hb.comp hq.measurable).aestronglyMeasurable K
      (.of_forall fun _ => test_bound h hK (pair_mem hG hs _))
  rw [dist_eq_norm,mean,mean,← integral_pull hp ha,← integral_pull hq hb,← integral_sub ia ib]
  have hi := (diff_int hF hG hs μ).const_mul C
  have hii : Integrable (fun z => ε + C*diff (pair F s z.1) (pair G s z.2)) μ :=
    (integrable_const _).add hi
  refine (norm_integral_le_of_norm_le hii (.of_forall fun _ =>
    hu _ (pair_mem hF hs _) _ (pair_mem hG hs _))).trans_eq ?_
  rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul,integral_const_mul]
  rfl

theorem xi_limit (h : E.valid)
    (hmax : ∀ n ≥ 1, (approx E n).sample.map (approx E n).M = E.ordinary.sample.map E.O)
    (μ : ℕ → Measure (Sample × Sample)) (hc : ∀ n ≥ 1, coupling (approx E n) E.ordinary (μ n))
    (ht : ∀ s ∈ Ioc (0:ℝ) 1, Tendsto (fun n => pathError (approx E n) E.ordinary s (μ n)) atTop (𝓝 0))
    (f : ℝ → ℝ) (hf : Continuous f) (hK : ∃ K, ∀ x, |f x| ≤ K) :
    Tendsto (fun n => xi (approx E n) E.q f) atTop (𝓝 (xi E.ordinary E.q f)) := by
  obtain ⟨K,hK⟩ := hK
  have hn (n : ℕ) (hn : 1 ≤ n) := finite h hn (hmax n hn)
  have he (n : ℕ) (ha : 1 ≤ n) := xi_mean h (hn n ha) hf hK
  have ht' : ∀ᵐ s ∂uniform, s ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  rw [(xi_mean h (original h) hf hK).1]
  refine Tendsto.congr' (f₁ := fun n => ∫ s, mean E (approx E n) f s ∂uniform)
    ((eventually_ge_atTop 1).mono fun n ha => (he n ha).1.symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => K)
    ((eventually_ge_atTop 1).mono fun n ha => (he n ha).2.aestronglyMeasurable)
    ((eventually_ge_atTop 1).mono fun n ha => ht'.mono fun _ hs =>
      mean_bound h (hn n ha) hK (Ioc_subset_Icc_self hs)) (integrable_const _) ?_
  filter_upwards [ht'] with s hs
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨C,hu⟩ := modulus h hf hK (half_pos hε)
  have hl := ((ht s hs).const_mul C).const_add (ε/2)
  rw [mul_zero,add_zero] at hl
  filter_upwards [eventually_ge_atTop 1,hl.eventually (gt_mem_nhds (half_lt_self hε))]
    with n ha hd
  exact (compare h (hn n ha) (original h) (Ioc_subset_Icc_self hs) hf hK hu (hc n ha)).trans_lt hd

end Sharp.Prices.Approx
