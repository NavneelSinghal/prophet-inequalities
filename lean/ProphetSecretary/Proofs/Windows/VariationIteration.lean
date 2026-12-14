module

public import ProphetSecretary.Proofs.Windows.Order

/-! The backward integral equation of win:variation. We allow a terminal value
`exp (-c)` so that restrictions to shorter intervals are covered as well. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Variation
open Percentile

variable {ρ G w z : Fn} {M t c a b x y : ℝ} {u v : Cut}

structure Data (ρ G : Fn) (M : ℝ) : Prop where
  anti : Antitone ρ
  bounds : ∀ x, ρ x ∈ unit
  cont : ContinuousOn G unit
  dec : AntitoneOn G unit
  range : ∀ x ∈ unit, G x ∈ Ioc 0 M
  pos : 0 < M

structure Slope (t : ℝ) (w : Fn) : Prop where
  time : t ∈ unit
  int : IntervalIntegrable w volume 0 t
  range : MapsTo w (Icc 0 t) unit

def prim (w : Fn) (x : ℝ) := ∫ s in (0:ℝ)..x, w s

def rate (ρ G w : Fn) (x : ℝ) := ρ x * G (prim w x)

def step (ρ G : Fn) (t c : ℝ) (w : Fn) (x : ℝ) :=
  exp (-c - ∫ s in x..t, rate ρ G w s)

structure State (ρ G : Fn) (t c : ℝ) (u : Cut) : Prop where
  slope : Slope t u.w
  primitive : EqOn u.Y (prim u.w) (Icc 0 t)
  fixed : EqOn u.w (step ρ G t c u.w) (Icc 0 t)

def Dominates (ρ G : Fn) (t c : ℝ) (u : Cut) :=
  ∀ z, Slope t z → (∀ x ∈ Icc 0 t, z x ≤ step ρ G t c z x) →
    ∀ x ∈ Icc 0 t, z x ≤ u.w x

lemma subint (hf : IntervalIntegrable w volume 0 t) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ t) : IntervalIntegrable w volume a b :=
  hf.mono_set (by rw [uIcc_of_le hab, uIcc_of_le (ha.trans (hab.trans hb))]
                  exact Icc_subset_Icc ha hb)

lemma integrable_uIcc (hf : IntervalIntegrable w volume 0 t) (ht : 0 ≤ t) :
    IntegrableOn w (uIcc 0 t) := by
  rw [uIcc_of_le ht]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hf

lemma uniform_limit {f : ℕ → Fn} (hab : a ≤ b) (h : ∀ n, IntervalIntegrable (f n) volume a b)
    (hB : ∀ n, ∀ x ∈ Icc a b, |f n x| ≤ M)
    (hlim : ∀ᵐ x ∂volume.restrict (Icc a b), Tendsto (fun n => f n x) atTop (𝓝 (w x))) :
    Tendsto (fun n => ∫ x in a..b, f n x) atTop (𝓝 (∫ x in a..b, w x)) := by
  simp only [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  refine tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun n => ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp (h n)).1)
    (integrable_const _) ?_ hlim
  intro n
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact (Real.norm_eq_abs _).trans_le (hB n x hx)

lemma Slope.cont (h : Slope t w) : ContinuousOn (prim w) (Icc 0 t) := by
  have hc := intervalIntegral.continuousOn_primitive_interval (integrable_uIcc h.int h.time.1)
  rw [uIcc_of_le h.time.1] at hc
  exact hc

lemma Slope.prim_bounds (h : Slope t w) (hx : x ∈ Icc 0 t) : prim w x ∈ Icc 0 x := by
  refine ⟨intervalIntegral.integral_nonneg hx.1 (fun s hs =>
    (h.range ⟨hs.1, hs.2.trans hx.2⟩).1), ?_⟩
  have H := intervalIntegral.integral_mono_on hx.1 (subint h.int le_rfl hx.1 hx.2)
    (intervalIntegrable_const (c := (1:ℝ))) fun s hs => (h.range ⟨hs.1, hs.2.trans hx.2⟩).2
  simpa [prim] using H

lemma Slope.maps (h : Slope t w) : MapsTo (prim w) (Icc 0 t) unit :=
  fun _ hx => ⟨(h.prim_bounds hx).1, (h.prim_bounds hx).2.trans (hx.2.trans h.time.2)⟩

lemma prim_mono (hw : Slope t w) (hz : Slope t z) (hle : ∀ x ∈ Icc 0 t, w x ≤ z x)
    (hx : x ∈ Icc 0 t) : prim w x ≤ prim z x :=
  intervalIntegral.integral_mono_on hx.1 (subint hw.int le_rfl hx.1 hx.2)
    (subint hz.int le_rfl hx.1 hx.2) fun s hs => hle s ⟨hs.1, hs.2.trans hx.2⟩

lemma Data.rate_int (d : Data ρ G M) (h : Slope t w) :
    IntervalIntegrable (rate ρ G w) volume 0 t :=
  d.anti.intervalIntegrable.mul_continuousOn (by
    rw [uIcc_of_le h.time.1]
    exact d.cont.comp h.cont h.maps)

lemma Data.rate_bounds (d : Data ρ G M) (h : Slope t w) (hx : x ∈ Icc 0 t) :
    rate ρ G w x ∈ Icc 0 M :=
  ⟨mul_nonneg (d.bounds x).1 (d.range _ (h.maps hx)).1.le,
   (mul_le_of_le_one_left (d.range _ (h.maps hx)).1.le (d.bounds x).2).trans
     (d.range _ (h.maps hx)).2⟩

lemma Data.step_cont (d : Data ρ G M) (h : Slope t w) (c : ℝ) :
    ContinuousOn (step ρ G t c w) (Icc 0 t) := by
  have H := intervalIntegral.continuousOn_primitive_interval_left
    (integrable_uIcc (d.rate_int h) h.time.1)
  rw [uIcc_of_le h.time.1] at H
  exact (continuousOn_const.sub H).rexp

lemma Data.advance (d : Data ρ G M) (h : Slope t w) (hc : 0 ≤ c) :
    Slope t (step ρ G t c w) := by
  refine ⟨h.time, (d.step_cont h c).intervalIntegrable_of_Icc h.time.1, ?_⟩
  intro x hx
  refine ⟨(exp_pos _).le, exp_le_one_iff.mpr (sub_nonpos.mpr ((neg_nonpos.mpr hc).trans ?_))⟩
  exact intervalIntegral.integral_nonneg hx.2 fun s hs =>
    (d.rate_bounds h ⟨hx.1.trans hs.1, hs.2⟩).1

lemma Data.step_mono (d : Data ρ G M) (hw : Slope t w) (hz : Slope t z)
    (hle : ∀ x ∈ Icc 0 t, w x ≤ z x) (c : ℝ) (hx : x ∈ Icc 0 t) :
    step ρ G t c w x ≤ step ρ G t c z x := by
  apply exp_le_exp.mpr
  apply sub_le_sub_left
  refine intervalIntegral.integral_mono_on hx.2 (subint (d.rate_int hz) hx.1 hx.2 le_rfl)
    (subint (d.rate_int hw) hx.1 hx.2 le_rfl) ?_
  intro s hs
  have hs' : s ∈ Icc 0 t := ⟨hx.1.trans hs.1, hs.2⟩
  exact mul_le_mul_of_nonneg_left (d.dec (hw.maps hs') (hz.maps hs')
    (prim_mono hw hz hle hs')) (d.bounds _).1


lemma Data.exists_state (d : Data ρ G M) (ht : t ∈ unit) (hc : 0 ≤ c) :
    ∃ u, State ρ G t c u ∧ Dominates ρ G t c u := by
  let f : ℕ → Fn := fun n => (step ρ G t c)^[n] (fun _ => 1)
  have succ (n : ℕ) : f (n+1) = step ρ G t c (f n) := Function.iterate_succ_apply' _ _ _
  have ok (n) : Slope t (f n) := by
    induction n with
    | zero => exact ⟨ht, intervalIntegrable_const, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩
    | succ n ih => rw [succ]; exact d.advance ih hc
  have dec (n) : ∀ x ∈ Icc 0 t, f (n+1) x ≤ f n x := by
    induction n with
    | zero => exact fun _ hx => ((ok 1).range hx).2
    | succ n ih =>
      intro x hx
      rw [succ (n+1)]
      exact (d.step_mono (ok _) (ok _) ih c hx).trans_eq (congrFun (succ n).symm _)
  let w : Fn := fun x => ⨅ n, f n x
  have lim (x) (hx : x ∈ Icc 0 t) : Tendsto (fun n => f n x) atTop (𝓝 (w x)) :=
    tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n => dec n _ hx)
      ⟨0, forall_mem_range.mpr fun n => ((ok n).range hx).1⟩
  have wr : MapsTo w (Icc 0 t) unit := fun x hx =>
    isClosed_Icc.mem_of_tendsto (lim x hx) (Eventually.of_forall fun n => (ok n).range hx)
  have hw : Slope t w := by
    refine ⟨ht, (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr ?_, wr⟩
    refine (integrable_const (1:ℝ)).mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mp (ok n).int).1)
      ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact lim x hx
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (wr hx).1]
      exact (wr hx).2
  have plim (x) (hx : x ∈ Icc 0 t) :
      Tendsto (fun n => prim (f n) x) atTop (𝓝 (prim w x)) := by
    refine uniform_limit (M := 1) hx.1 (fun n => subint (ok n).int le_rfl hx.1 hx.2) ?_ ?_
    · intro n s hs
      have h := (ok n).range ⟨hs.1, hs.2.trans hx.2⟩
      rw [abs_of_nonneg h.1]; exact h.2
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact lim s ⟨hs.1, hs.2.trans hx.2⟩
  refine ⟨⟨prim w, w⟩, ⟨hw, fun _ _ => rfl, ?_⟩, ?_⟩
  · intro x hx
    have rlim : Tendsto (fun n => ∫ s in x..t, rate ρ G (f n) s) atTop
        (𝓝 (∫ s in x..t, rate ρ G w s)) := by
      refine uniform_limit (M := M) hx.2 (fun n =>
        subint (d.rate_int (ok n)) hx.1 hx.2 le_rfl) ?_ ?_
      · intro n s hs
        have h := d.rate_bounds (ok n) ⟨hx.1.trans hs.1, hs.2⟩
        rw [abs_of_nonneg h.1]
        exact h.2
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        have h : s ∈ Icc 0 t := ⟨hx.1.trans hs.1, hs.2⟩
        exact tendsto_const_nhds.mul ((d.cont _ (hw.maps h)).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨plim s h,
          Eventually.of_forall fun n => (ok n).maps h⟩))
    apply tendsto_nhds_unique ((lim x hx).comp (tendsto_add_atTop_nat 1))
    simp only [Function.comp_def, succ]
    exact (tendsto_const_nhds.sub rlim).rexp
  · intro z hz hsub x hx
    refine ge_of_tendsto (lim x hx) (Eventually.of_forall ?_)
    have bound (n) : ∀ s ∈ Icc 0 t, z s ≤ f n s := by
      induction n with
      | zero => exact fun _ hs => (hz.range hs).2
      | succ n ih =>
        intro s hs
        rw [succ]
        exact (hsub s hs).trans (d.step_mono hz (ok n) ih c hs)
    exact fun n => bound n x hx

end Sharp.Windows.Variation
