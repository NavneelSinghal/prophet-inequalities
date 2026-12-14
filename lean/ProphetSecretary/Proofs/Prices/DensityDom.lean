module

public import ProphetSecretary.Prices
import all ProphetSecretary.Proofs.Games.FirstReachLaw
import all ProphetSecretary.Proofs.Games.CalDerivative
import all ProphetSecretary.Proofs.Games.Terminal
import all ProphetSecretary.Proofs.Prices.ApproxTailFail
import all ProphetSecretary.Proofs.Prices.ApproxXi
import ProphetSecretary.Proofs.Games.CutRestore
import ProphetSecretary.Proofs.Games.Ignore
import Mathlib.Tactic.Ring

/-! Fix the ordinary arrival times and resample the marks and the stream.
The chance of no earlier positive offer is exactly the weight in xi. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Sharp.Cloud
namespace Sharp.Prices.Density
open Game PS

variable {E : Normal} {s : ℝ}

private def combine (z : Sample × Sample) : Sample :=
  (fun i => ((z.1.1 i).1,(z.2.1 i).2),z.2.2)

private theorem combine_map (h : E.valid) :
    MeasurePreserving combine (E.ordinary.sample.prod E.G.sample) E.G.sample := by
  have hb := h.2.2.2.1
  have ho := Approx.ordinary_bound h
  have := clocks_prob hb
  have := batches_prob hb
  have := clocks_prob ho
  have := batches_prob ho
  have hl (i : ℕ) : MeasurePreserving (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.1.1,p.2.2))
      ((E.ordinary.clocks i).prod (E.G.clocks i)) (E.G.clocks i) := by
    have := Cut.labelLaw_prob hb i
    have := Cut.labelLaw_prob ho i
    have hm := ((measurePreserving_fst (μ:=uniform) (ν:=uniform)).prod
      (measurePreserving_snd (μ:=Cut.labelLaw E.ordinary i) (ν:=Cut.labelLaw E.G i))).comp
      (Cut.regroup uniform (Cut.labelLaw E.ordinary i) uniform (Cut.labelLaw E.G i))
    exact hm
  exact ((Cut.pair_map hl).prod measurePreserving_snd).comp (Cut.regroup
    (Measure.infinitePi E.ordinary.clocks) (Measure.infinitePi E.ordinary.batches)
    (Measure.infinitePi E.G.clocks) (Measure.infinitePi E.G.batches))

private def link (z : (Sample × ℝ) × Sample) : Sample × ℝ :=
  (combine (z.1.1,z.2),1-z.1.2)

private theorem link_map (h : E.valid) :
    MeasurePreserving link ((E.ordinary.sample.prod uniform).prod E.G.sample)
      (E.G.sample.prod uniform) := by
  have := sample_prob h.2.2.2.1
  have := sample_prob (Approx.ordinary_bound h)
  have h₁ := measurePreserving_prodAssoc E.ordinary.sample uniform E.G.sample
  have h₂ := (MeasurePreserving.id E.ordinary.sample).prod
    (Measure.measurePreserving_swap (μ:=uniform) (ν:=E.G.sample))
  have h₃ := (measurePreserving_prodAssoc E.ordinary.sample E.G.sample uniform).symm _
  exact ((combine_map h).prod Cut.flip_uniform).comp (h₃.comp (h₂.comp h₁))

private def zeroMark (T : Set ℕ) (i : ℕ) : Set (ℝ × ℝ) :=
  if i ∈ T then univ ×ˢ ({0} : Set ℝ) else univ

private def safe (T : Set ℕ) (t : ℝ) : Set Sample :=
  univ.pi (zeroMark T) ×ˢ univ.pi (fun _ : ℕ => Slots.avoid (First.early t))

private theorem zeroMark_meas (T : Set ℕ) (i : ℕ) : MeasurableSet (zeroMark T i) := by
  unfold zeroMark
  split
  · exact MeasurableSet.univ.prod (measurableSet_singleton _)
  · exact .univ

private theorem labels (h : E.valid) {T : Set ℕ} (hT : T ⊆ E.ordinary.active) :
    (Measure.infinitePi E.G.clocks).real (univ.pi (zeroMark T)) =
      Approx.noneProb E.ordinary T := by
  have hb := h.2.2.2.1
  have := clocks_prob hb
  let a := fun i => E.G.clocks i (zeroMark T i)
  have ha (i : ℕ) : a i ≤ 1 := prob_le_one
  have htend := (ENNReal.tendsto_toReal
    ((tprod_le_one ha).trans_lt ENNReal.one_lt_top).ne).comp
      (ENNReal.multipliable_of_le_one ha).hasProd
  have hp : HasProd (fun i => (a i).toReal) (∏' i, a i).toReal := by
    simpa only [Function.comp_def, ENNReal.toReal_prod] using! htend
  rw [Measure.real,Measure.infinitePi_pi_univ _ (zeroMark_meas T)]
  have he : (fun i => (a i).toReal) = Approx.factor E.ordinary T := by
    funext i
    change (E.G.clocks i).real (zeroMark T i) = _
    by_cases hi : i ∈ T
    · have hG := (hT hi).1
      have := (hb.2.2.1 i hG).1.1
      rw [Approx.factor,Set.mulIndicator_of_mem hi,zeroMark,ite_eq_left hi,
        clocks,ite_eq_left hG,measureReal_prod_prod,probReal_univ,one_mul]
      rfl
    · simp [zeroMark,Approx.factor,hi]
  rw [he] at hp
  exact hp.unique (Approx.factor_prod (Approx.ordinary_bound h) hT)

private theorem q_le (h : E.valid) (hs : s ∈ Icc 0 1) (w : Sample) :
    E.q ≤ probLeft E.ordinary s w := by
  rw [← Approx.ordinary_zero E]
  exact (Approx.probLeft_mem (Approx.ordinary_bound h) (Approx.positive h) hs w).1

private theorem safe_mass (h : E.valid) (hs : s ∈ Icc 0 1) (w : Sample) :
    E.q / probLeft E.ordinary s w =
      E.G.sample.real (safe (E.ordinary.active \ E.ordinary.pending w (1-s)) (1-s)) := by
  have hb := h.2.2.2.1
  have ho := Approx.ordinary_bound h
  have := clocks_prob hb
  have := batches_prob hb
  have hv := Approx.positive h
  have : IsFiniteMeasure E.G.ν := ⟨hv.1⟩
  have hp : E.G.ν.real (Ioi 0) = E.ordinary.ν.real univ :=
    measureReal_congr (hv.2.mono fun _ hy => ⟨fun _ => trivial,fun _ => hy.1⟩)
  let S := E.ordinary.pending w (1-s)
  let T := E.ordinary.active \ S
  have hS : S ⊆ E.ordinary.active := fun _ hi => hi.1
  have hT : T ⊆ E.ordinary.active := sdiff_subset
  have hu := Approx.none_union ho hS hT disjoint_sdiff_right
  rw [union_sdiff_cancel hS] at hu
  have ht : 1-s ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
  have hq : 0 < E.q := h.2.2.2.2.2.2.2.2.2.2.1.1
  rw [div_eq_iff (hq.trans_le (q_le h hs w)).ne',← Approx.ordinary_zero E,
    show E.O = E.ordinary.M from rfl,← Approx.fail_full ho hv]
  change exp (-1 * E.ordinary.ν.real univ) * Approx.noneProb E.ordinary E.ordinary.active =
    ((Measure.infinitePi E.G.clocks).prod (Measure.infinitePi E.G.batches)).real (safe T (1-s)) *
    (exp (-s * E.ordinary.ν.real univ) * Approx.noneProb E.ordinary S)
  rw [safe,measureReal_prod_prod,labels h hT,First.stream_prob E.G ht,hp,hu,
    show -1 * E.ordinary.ν.real univ =
      -((1-s)*E.ordinary.ν.real univ) + -s*E.ordinary.ν.real univ by ring,exp_add]
  ring

private theorem safe_reach (h : E.valid) (w : Sample) :
    safe (E.ordinary.active \ E.ordinary.pending w (1-s)) (1-s) ⊆
      {q | E.G.H 1 (1-s) (combine (w,q))} := by
  rintro q ⟨hl,ht⟩ e ⟨⟨he,hj⟩,hp⟩
  have hpos : 0 < amount e := by
    have hu : remaining e ∈ Icc (0:ℝ) 1 :=
      ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
    exact lt_of_le_of_lt (le_trans
      (add_nonneg (mul_nonneg hu.1 h.2.2.2.1.2.1) h.1.1.2.1.ge)
      (wait_le_V (bounded_subset h.2.2.2.1 _ hu))) hp
  refine le_of_not_gt fun hearly => ?_
  rcases he with ⟨i,hi,rfl⟩|⟨p,hp',rfl⟩
  · have hi' : i ∈ E.ordinary.active := ⟨hi,hj.resolve_left one_ne_zero⟩
    have hi'' : i ∈ E.ordinary.active \ E.ordinary.pending w (1-s) :=
      ⟨hi',fun hm => not_lt_of_ge hearly.le hm.2⟩
    have hz := hl i trivial
    rw [zeroMark,ite_eq_left hi''] at hz
    exact hpos.ne' (mem_singleton_iff.mp hz.2)
  · obtain ⟨k,hk⟩ := mem_iUnion.mp hp'
    exact disjoint_left.mp (ht k trivial) hk ⟨hearly,hpos⟩

private theorem weight_le (h : E.valid) (hs : s ∈ Icc 0 1) (w : Sample) :
    E.q / probLeft E.ordinary s w ≤
      E.G.sample.real {q | E.G.H 1 (1-s) (combine (w,q))} := by
  have := sample_prob h.2.2.2.1
  rw [safe_mass h hs w]
  exact measureReal_mono (safe_reach h w)

private theorem W_eq (E : Normal) (s : ℝ) (w q : Sample) :
    E.G.W 1 (1-s) (combine (w,q)) = Prices.price E.ordinary s w := by
  rw [W,sub_sub_cancel]
  let S := E.ordinary.pending w (1-s)
  have ho : S ⊆ E.ordinary.active := fun _ hi => hi.1
  have hg : S ⊆ E.G.active := fun _ hi => (ho hi).1
  change (E.G.subset S s).V = (E.ordinary.subset S s).V
  rw [Game.subset,Game.subset,inter_eq_right.mpr hg,inter_eq_right.mpr ho]
  rfl

private def trial (E : Normal) (x : ℝ) (z : Sample × ℝ) :=
  ind (E.G.H 1 z.2 z.1 ∧ E.G.W 1 (max 0 (min 1 z.2)) z.1 ≤ x)

private def avg (E : Normal) (x : ℝ) (z : Sample × ℝ) :=
  ∫ q, trial E x (link (z,q)) ∂E.G.sample

private theorem avg_eq (h : E.valid) (x : ℝ) :
    Integrable (avg E x) (E.ordinary.sample.prod uniform) ∧
    E.G.R 1 x = ∫ z, avg E x z ∂E.ordinary.sample.prod uniform := by
  have hb := h.2.2.2.1
  have hz := h.1.1.2.1
  have := sample_prob hb
  have := sample_prob (Approx.ordinary_bound h)
  have hm : Measurable (trial E x) :=
    Measurable.ite ((measurableSet_setOfPred.mpr (measurable_H hb hz 1)).inter
      (measurableSet_le (measurable_W hb hz 1) measurable_const)) measurable_const measurable_const
  have hi : Integrable (trial E x) (E.G.sample.prod uniform) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun z => ?_)
    unfold trial ind
    split <;> simp
  have hp := link_map h
  have hi' := hp.integrable_comp_of_integrable hi
  refine ⟨hi'.integral_prod_left,?_⟩
  have hJ : 0 < E.G.J := h.2.1.symm ▸ zero_lt_one
  have hfix := Cal.fixed hb hz hJ 1 x
  have ht : ∀ᵐ z ∂E.G.sample.prod uniform, z.2 ∈ Ioc (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  have he : (fun z : Sample × ℝ => ind (E.G.H 1 z.2 z.1 ∧ E.G.W 1 z.2 z.1 < x))
      =ᵐ[E.G.sample.prod uniform] trial E x := by
    filter_upwards [hfix,ht] with z hne htime
    change x ≠ E.G.W 1 (max 0 (min 1 z.2)) z.1 at hne
    rw [W_clamp _ _ _ (Ioc_subset_Icc_self htime)] at hne
    rw [trial,W_clamp _ _ _ (Ioc_subset_Icc_self htime),
      show E.G.W 1 z.2 z.1 < x ↔ E.G.W 1 z.2 z.1 ≤ x from
        ⟨le_of_lt,fun hl => hl.lt_of_ne hne.symm⟩]
  refine Eq.trans ?_ ((integral_congr_ae he).trans ?_)
  · rw [R,integral_prod _ (hi.congr he.symm)]
    simp only [intervalIntegral.integral_of_le zero_le_one,uniform]
  · rw [← Game.integral_pull hp hm]
    exact integral_prod _ hi'

private theorem avg_eval (h : E.valid) (x : ℝ) (w : Sample) (hs : s ∈ Icc 0 1) :
    avg E x (w,s) =
      E.G.sample.real {q | E.G.H 1 (1-s) (combine (w,q))} *
      ind (Prices.price E.ordinary s w ≤ x) := by
  have ht : 1-s ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
  have hm : MeasurableSet {q | E.G.H 1 (1-s) (combine (w,q))} :=
    measurableSet_setOfPred.mpr ((measurable_H h.2.2.2.1 h.1.1.2.1 1).comp
      (((link_map h).measurable).comp (measurable_prodMk_left (x:=(w,s)))))
  simp only [avg,trial,link,W_clamp _ _ _ ht,W_eq]
  by_cases hx : Prices.price E.ordinary s w ≤ x
  · simp only [hx,and_true,ind,ite_true,mul_one]
    exact integral_indicator_one hm
  · simp [ind,hx]

private def weight (E : Normal) (x : ℝ) (z : Sample × ℝ) :=
  E.q / probLeft E.ordinary z.2 z.1 *
    ind (Prices.price E.ordinary (max 0 (min 1 z.2)) z.1 ≤ x)

private theorem weight_eq (h : E.valid) (x : ℝ) :
    Integrable (weight E x) (E.ordinary.sample.prod uniform) ∧
    xiCDF E.ordinary E.q x = ∫ z, weight E x z ∂E.ordinary.sample.prod uniform := by
  have hb := Approx.ordinary_bound h
  have := sample_prob hb
  have hm : Measurable (weight E x) :=
    (measurable_const.div (Approx.measurable_probLeft hb)).mul (Measurable.ite
      (measurableSet_le (Approx.measurable_price hb h.1.1.2.1) measurable_const)
      measurable_const measurable_const)
  have hi : Integrable (weight E x) (E.ordinary.sample.prod uniform) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    have ht : ∀ᵐ z ∂E.ordinary.sample.prod uniform, z.2 ∈ Ioc (0:ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [ht] with z hz
    have hq : 0 < E.q := h.2.2.2.2.2.2.2.2.2.2.1.1
    have hle := q_le h (Ioc_subset_Icc_self hz) z.1
    have hd := hq.trans_le hle
    unfold weight ind
    split
    · rw [mul_one,Real.norm_of_nonneg (div_nonneg hq.le hd.le)]
      exact (div_le_one hd).mpr hle
    · simp
  refine ⟨hi,?_⟩
  rw [xiCDF,xi,integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with w
  rw [intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [weight,min_eq_right ht.2,max_eq_right ht.1.le]

public theorem cdf_le (h : E.valid) (x : ℝ) :
    xiCDF E.ordinary E.q x ≤ E.G.R 1 x := by
  have := sample_prob (Approx.ordinary_bound h)
  obtain ⟨h₁,e₁⟩ := weight_eq h x
  obtain ⟨h₂,e₂⟩ := avg_eq h x
  rw [e₁,e₂]
  refine integral_mono_ae h₁ h₂ ?_
  have ht : ∀ᵐ z ∂E.ordinary.sample.prod uniform, z.2 ∈ Ioc (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ht] with ⟨w,s⟩ hs
  have hs' : s ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self hs
  simp only [weight,min_eq_right hs'.2,max_eq_right hs'.1,avg_eval h _ w hs']
  refine mul_le_mul_of_nonneg_right (weight_le h hs' w) ?_
  unfold ind
  split <;> simp

public theorem survival (h : E.valid) {x y : ℝ} (_hx : 0 < x) (hxy : x < y) :
    xiCDF E.ordinary E.q y - xiCDF E.ordinary E.q x ≤ E.G.R 1 y - E.G.R 1 x := by
  have := sample_prob (Approx.ordinary_bound h)
  obtain ⟨h₁,e₁⟩ := weight_eq h y
  obtain ⟨h₂,e₂⟩ := weight_eq h x
  obtain ⟨h₃,e₃⟩ := avg_eq h y
  obtain ⟨h₄,e₄⟩ := avg_eq h x
  rw [e₁,e₂,e₃,e₄,← integral_sub h₁ h₂,← integral_sub h₃ h₄]
  refine integral_mono_ae (h₁.sub h₂) (h₃.sub h₄) ?_
  have ht : ∀ᵐ z ∂E.ordinary.sample.prod uniform, z.2 ∈ Ioc (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ht] with ⟨w,s⟩ hs
  have hs' : s ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self hs
  simp only [weight,min_eq_right hs'.2,max_eq_right hs'.1,
    avg_eval h _ w hs',← mul_sub]
  refine mul_le_mul_of_nonneg_right (weight_le h hs' w) (sub_nonneg.mpr ?_)
  by_cases hx : Prices.price E.ordinary s w ≤ x
  · simp [ind,hx,hx.trans hxy.le]
  · simp only [ind,hx,ite_false]
    split <;> simp

end Sharp.Prices.Density
