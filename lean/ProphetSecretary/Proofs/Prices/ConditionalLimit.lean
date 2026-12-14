module

public import ProphetSecretary.Proofs.Prices.ApproxData
public import ProphetSecretary.Proofs.Prices.ApproxFailure
public import ProphetSecretary.Proofs.Games.PercentileWaitLaw
import Mathlib.Tactic.Linarith

/-! Extend the conditional ratio from finite sets to countably many labels.
Use the same clocks for all finite prefixes. For the strict cutoff, use
the indicator of the full price throughout the limit. It is bounded above
by each finite indicator, including at a possible atom of the full price. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Conditional
open Game PS

variable {E : Normal} {S T U : Set ℕ} {ξ s : ℝ} {f : ℝ → ℝ}
private abbrev Point := ℝ × Sample

private def rest (T : Set ℕ) (ξ : ℝ) (z : Point) :=
  {i ∈ T | 1-z.1/ξ < (z.2.1 i).1}

private def horizon (z : Point) := max 0 (min 1 z.1)

private theorem time_mem (z : Point) : horizon z ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

private def obs (E : Normal) (T U : Set ℕ) (ξ : ℝ) (f : ℝ → ℝ) (z : Point) :=
  f (E.ordinary.v (rest T ξ z) (horizon z)) /
    fail E.ordinary (rest U ξ z) (horizon z)

private theorem rest_sub (hT : T ⊆ E.ordinary.active) (ξ : ℝ) (z : Point) :
    rest T ξ z ⊆ E.ordinary.active := fun _ hi => hT hi.1

private theorem q_pos (h : E.valid) : 0 < E.q := h.2.2.2.2.2.2.2.2.2.2.1.1

private theorem lower (h : E.valid) (hS : S ⊆ E.ordinary.active) (hs : s ∈ Icc 0 1) :
    E.q ≤ fail E.ordinary S s := by
  let w : Sample := (fun i => (if i ∈ S then 2 else -1,0),fun _ => (0,fun _ => (0,0)))
  have he : E.ordinary.pending w (1-s) = S := by
    ext i
    by_cases hi : i ∈ S
    · simp [Game.pending,w,hi,hS hi,show 1-s < 2 by linarith [hs.1]]
    · simp [Game.pending,w,hi,show ¬ 1-s < -1 by linarith [hs.2]]
  have hp := (Approx.probLeft_mem (Approx.ordinary_bound h) (Approx.positive h) hs w).1
  rw [probLeft,he,measureReal_def,Measure.map_apply E.ordinary.measurable_M measurableSet_Iic] at hp
  refine le_trans (le_of_eq ?_) hp
  apply congrArg ENNReal.toReal
  apply congrArg E.ordinary.sample
  ext u
  change E.ordinary.M u = 0 ↔ E.ordinary.M u ≤ 0
  exact ⟨le_of_eq,fun hh => le_antisymm hh (E.ordinary.M_nonneg _)⟩

private theorem meas_obs (h : E.valid) (hT : T ⊆ E.ordinary.active)
    (hU : U ⊆ E.ordinary.active) (ξ : ℝ) (hf : Measurable f) :
    Measurable (obs E T U ξ f) := by
  have hb := Approx.ordinary_bound h
  have hm (A : Set ℕ) (i : ℕ) : MeasurableSet {z : Point | i ∈ rest A ξ z} :=
    (MeasurableSet.const _).inter (measurableSet_lt
      (measurable_const.sub (measurable_fst.div_const ξ))
      ((measurable_pi_apply i).comp measurable_snd.fst).fst)
  have ht : Measurable horizon := measurable_const.max (measurable_const.min measurable_fst)
  have hv : Measurable (fun z => E.ordinary.v (rest T ξ z) (horizon z)) := by
    have hu : Measurable (fun z : Point => fun i => i ∈ rest T ξ z) :=
      Measurable.of_eval fun i => measurableSet_setOfPred.mp (hm T i)
    have he (z : Point) : {i ∈ E.ordinary.active | i ∈ rest T ξ z} = rest T ξ z :=
      inter_eq_right.mpr (rest_sub hT ξ z)
    have hc (z : Point) : max 0 (min 1 (horizon z)) = horizon z := by simp [horizon]
    simpa only [Function.comp_def,he,hc] using!
      (Cut.measurable_v hb h.1.1.2.1).comp (hu.prodMk ht)
  have hd : Measurable (fun z => fail E.ordinary (rest U ξ z) (horizon z)) := by
    have ha (i : ℕ) : Measurable (fun z => Approx.factor E.ordinary (rest U ξ z) i) :=
      Measurable.ite (hm U i) measurable_const measurable_const
    refine Measurable.mul (ht.neg.mul_const _).exp
      (measurable_of_tendsto_metrizable (fun n => Finset.measurable_fun_prod
        (Finset.range n) fun i _ => ha i) (tendsto_pi_nhds.mpr fun z => ?_))
    exact (Approx.factor_prod hb (rest_sub hU ξ z)).tendsto_prod_nat
  exact (hf.comp hv).div hd

private theorem obs_bound (h : E.valid) (T : Set ℕ) (hU : U ⊆ E.ordinary.active)
    (ξ : ℝ) {C : ℝ} (hc : ∀ x, 0 ≤ x → |f x| ≤ C) (z : Point) :
    ‖obs E T U ξ f z‖ ≤ C / E.q := by
  have hd := lower h (rest_sub hU ξ z) (time_mem z)
  have hv := wait_le_V (bounded_subset (Approx.ordinary_bound h) (rest T ξ z) (time_mem z))
  have hz : E.ordinary.bonus = 0 := h.1.1.2.1
  change horizon z * E.ordinary.J + E.ordinary.bonus ≤ E.ordinary.v (rest T ξ z) (horizon z) at hv
  rw [hz,add_zero] at hv
  have hp := (mul_nonneg (time_mem z).1 (Approx.ordinary_bound h).2.1).trans hv
  rw [obs,Real.norm_eq_abs,abs_div,abs_of_pos ((q_pos h).trans_le hd)]
  exact div_le_div₀ ((abs_nonneg _).trans (hc _ hp)) (hc _ hp) (q_pos h) hd

private def joint (E : Normal) (S : Set ℕ) (ξ : ℝ) : Measure Point :=
  (volume.restrict (Ioc 0 ξ)).prod (E.ordinary.subset S ξ).sample

private theorem finite_joint (h : E.valid) (S : Set ℕ) (hξ : ξ ∈ Ioc 0 1) :
    IsFiniteMeasure (joint E S ξ) := by
  have := sample_prob (bounded_subset (Approx.ordinary_bound h) S (Ioc_subset_Icc_self hξ))
  unfold joint
  infer_instance

private theorem int_obs (h : E.valid) (S : Set ℕ) (hξ : ξ ∈ Ioc 0 1)
    (hT : T ⊆ E.ordinary.active) (hU : U ⊆ E.ordinary.active)
    (hf : Measurable f) {C : ℝ} (hc : ∀ x, 0 ≤ x → |f x| ≤ C) :
    Integrable (obs E T U ξ f) (joint E S ξ) := by
  have := finite_joint h S hξ
  exact Integrable.of_bound (meas_obs h hT hU _ hf).aestronglyMeasurable _
    (.of_forall (obs_bound h T hU ξ hc))

private theorem on_joint (h : E.valid) (S : Set ℕ) (hξ : ξ ∈ Ioc 0 1)
    (hT : T ⊆ E.ordinary.active) (he : T = S ∨ T.Finite)
    (hf : Measurable f) {C : ℝ} (hc : ∀ x, 0 ≤ x → |f x| ≤ C) :
    (∫ z, obs E T T ξ f z ∂joint E S ξ) = conditional E.ordinary T ξ f := by
  have hb (A : Set ℕ) := bounded_subset (Approx.ordinary_bound h) A (Ioc_subset_Icc_self hξ)
  have := sample_prob (hb S)
  rw [joint,integral_prod _ (int_obs h S hξ hT hT hf hc)]
  unfold conditional
  rw [intervalIntegral.integral_of_le hξ.1.le]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have ht (w : Sample) : horizon (s,w) = s :=
    by simp [horizon,min_eq_right (hs.2.trans hξ.2),max_eq_right hs.1.le]
  have hr (w : Sample) : (E.ordinary.subset T ξ).pending w (1-s/ξ) = rest T ξ (s,w) := by
    simp [Game.pending,Game.subset,rest,inter_eq_right.mpr hT]
  simp only [obs,ht,hr]
  rcases he with rfl|hfin
  · rfl
  · have hs' : s/ξ ∈ Ioc 0 1 := ⟨div_pos hs.1 hξ.1,(div_le_one hξ.1).mpr hs.2⟩
    let g (A : Set ℕ) := f (E.ordinary.v A s) / fail E.ordinary A s
    have ha := (Percentile.pending_average (hb S) hfin.toFinset hs' g).trans
      (Percentile.pending_average (hb T) hfin.toFinset hs' g).symm
    rw [hfin.coe_toFinset] at ha
    exact ha

private theorem v_limit (h : E.valid) (S : Set ℕ) (hs : s ∈ Icc 0 1) :
    Tendsto (fun n => E.ordinary.v (S ∩ Iio n) s) atTop (𝓝 (E.ordinary.v S s)) := by
  have hb := Approx.ordinary_bound h
  have hz : E.ordinary.bonus = 0 := h.1.1.2.1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    ((Cut.uniform_v hb hz S).tendsto_at hs) tendsto_const_nhds ?_
    (fun n => v_mono hb hs inter_subset_left)
  intro n
  have he : (Cut.cut E.ordinary n).v S s = (Cut.cut E.ordinary n).v (S ∩ Iio n) s := by
    simp [Game.v,Game.subset,Cut.cut,inter_assoc,inter_left_comm,inter_comm]
  exact he.trans_le (Cut.v_estimate hb hz _ hs n).1

private theorem fail_limit (h : E.valid) (hS : S ⊆ E.ordinary.active) (s : ℝ) :
    Tendsto (fun n => fail E.ordinary (S ∩ Iio n) s) atTop (𝓝 (fail E.ordinary S s)) := by
  have hb := Approx.ordinary_bound h
  refine Tendsto.const_mul _ (Tendsto.congr' (.of_forall fun n => ?_)
    (Approx.factor_prod hb hS).tendsto_prod_nat)
  have ha : S ∩ Iio n ⊆ E.ordinary.active := inter_subset_left.trans hS
  dsimp only
  rw [← (Approx.factor_prod hb ha).tprod_eq,tprod_eq_prod (s := Finset.range n)]
  · exact Finset.prod_congr rfl fun i hi => by
      simp [Approx.factor,Finset.mem_range.mp hi,Set.mulIndicator]
  · intro i hi
    simp [Approx.factor,Finset.mem_range.not.mp hi,Set.mulIndicator]

private theorem obs_limit (h : E.valid) (hS : S ⊆ E.ordinary.active) (hξ : ξ ∈ Ioc 0 1)
    (hf : Measurable f) {C : ℝ} (hc : ∀ x, 0 ≤ x → |f x| ≤ C)
    (A : ℕ → Set ℕ) (ha : ∀ n, A n ⊆ E.ordinary.active)
    (ht : ∀ z, Tendsto (fun n => f (E.ordinary.v (rest (A n) ξ z) (horizon z))) atTop
      (𝓝 (f (E.ordinary.v (rest S ξ z) (horizon z))))) :
    Tendsto (fun n => ∫ z, obs E (A n) (S ∩ Iio n) ξ f z ∂joint E S ξ)
      atTop (𝓝 (conditional E.ordinary S ξ f)) := by
  have := finite_joint h S hξ
  have hu (n : ℕ) : S ∩ Iio n ⊆ E.ordinary.active := inter_subset_left.trans hS
  rw [← on_joint h S hξ hS (.inl rfl) hf hc]
  refine tendsto_integral_of_dominated_convergence (fun _ => C / E.q)
    (fun n => (meas_obs h (ha n) (hu n) ξ hf).aestronglyMeasurable) (integrable_const _)
    (fun n => .of_forall (obs_bound h _ (hu n) ξ hc)) (.of_forall fun z => ?_)
  have hd := fail_limit h (rest_sub hS ξ z) (horizon z)
  have he (n : ℕ) : rest S ξ z ∩ Iio n = rest (S ∩ Iio n) ξ z := by
    ext i
    exact and_right_comm
  simp_rw [he] at hd
  exact (ht z).div hd ((q_pos h).trans_le (lower h (rest_sub hS ξ z) (time_mem z))).ne'

theorem of_finite {E : Normal} (h : E.valid) {S : Set ℕ} (hS : S ⊆ E.ordinary.active)
    {ξ : ℝ} (hξ : ξ ∈ Ioc 0 1) (hz : 0 ≤ (data E).Z)
    (hfinite : ∀ T : Finset ℕ, (T : Set ℕ) ⊆ E.ordinary.active →
      (data E).Z * conditional E.ordinary T ξ (fun x => ind (x < E.a)) ≤
        conditional E.ordinary T ξ (fun x => pos (E.a-x))) :
    (data E).Z * conditional E.ordinary S ξ (fun x => ind (x < E.a)) ≤
      conditional E.ordinary S ξ (fun x => pos (E.a-x)) := by
  let f (x : ℝ) := ind (x < E.a)
  let g (x : ℝ) := pos (E.a-x)
  have hf : Measurable f :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const
  have hg : Continuous g := (continuous_const.sub continuous_id).max continuous_const
  have hf' (x : ℝ) (_ : 0 ≤ x) : |f x| ≤ 1 := by simp [f,ind]; split <;> simp
  have hg' (x : ℝ) (hx : 0 ≤ x) : |g x| ≤ |E.a| := by
    rw [abs_of_nonneg (show 0 ≤ g x from le_max_right _ _)]
    exact max_le ((sub_le_self E.a hx).trans (le_abs_self _)) (abs_nonneg _)
  have ht (n : ℕ) : S ∩ Iio n ⊆ E.ordinary.active := inter_subset_left.trans hS
  have hl := obs_limit h hS hξ hf hf' (fun _ => S) (fun _ => hS) (fun _ => tendsto_const_nhds)
  have hr := obs_limit h hS hξ hg.measurable hg' (fun n => S ∩ Iio n) ht (by
    intro z
    have he (n : ℕ) : rest (S ∩ Iio n) ξ z = rest S ξ z ∩ Iio n := by
      ext i
      exact and_right_comm
    simp_rw [he]
    exact hg.continuousAt.tendsto.comp (v_limit h _ (time_mem z)))
  apply le_of_tendsto_of_tendsto (hl.const_mul (data E).Z) hr
  filter_upwards with n
  let T := S ∩ Iio n
  have fin : T.Finite := (finite_Iio n).inter_of_right _
  have hh := hfinite fin.toFinset (fin.coe_toFinset.subset.trans (ht n))
  rw [fin.coe_toFinset,← on_joint h S hξ (ht n) (.inr fin) hf hf',
    ← on_joint h S hξ (ht n) (.inr fin) hg.measurable hg'] at hh
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hz) hh
  refine integral_mono (int_obs h S hξ hS (ht n) hf hf') (int_obs h S hξ (ht n) (ht n) hf hf') ?_
  intro z
  have hd := (q_pos h).trans_le (lower h (rest_sub (ht n) ξ z) (time_mem z))
  apply div_le_div_of_nonneg_right _ hd.le
  have hv := v_mono (Approx.ordinary_bound h) (time_mem z)
    (show rest T ξ z ⊆ rest S ξ z from fun _ hi => ⟨hi.1.1,hi.2⟩)
  change f (E.ordinary.v (rest S ξ z) (horizon z)) ≤ f (E.ordinary.v (rest T ξ z) (horizon z))
  unfold f ind
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact (h2 (hv.trans_lt h1)).elim
  · exact zero_le_one
  · exact le_rfl

end Sharp.Prices.Conditional
