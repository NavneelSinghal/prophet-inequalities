module

public import ProphetSecretary.Proofs.Windows.VariationIteration

/-! Properties of the cut equation. Restricting the solution changes
the terminal value by the integrated rate on the removed interval.
The equation for the slope follows by absolute continuity. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Variation
open Percentile

variable {ρ G w z : Fn} {M t c a b x y : ℝ} {u v : Cut}

lemma prim_deriv (ht : 0 ≤ t) (h : ContinuousOn w (Icc 0 t)) (hx : x ∈ Ioo 0 t) :
    HasDerivAt (prim w) (w x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (subint (h.intervalIntegrable_of_Icc ht) le_rfl hx.1.le hx.2.le)
    ((h.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ hx)
    (h.continuousAt (Icc_mem_nhds hx.1 hx.2))

lemma State.maps (s : State ρ G t c u) : MapsTo u.Y (Icc 0 t) unit := by
  intro x hx
  rw [s.primitive hx]
  exact s.slope.maps hx

lemma State.cont (s : State ρ G t c u) : ContinuousOn u.Y (Icc 0 t) :=
  s.slope.cont.congr s.primitive

lemma State.zero (s : State ρ G t c u) : u.Y 0 = 0 := by
  rw [s.primitive (left_mem_Icc.mpr s.slope.time.1)]
  simp [prim]

lemma State.pos (s : State ρ G t c u) (hx : x ∈ Icc 0 t) : 0 < u.w x := by
  rw [s.fixed hx]
  exact exp_pos _

lemma State.terminal (s : State ρ G t c u) : u.w t = exp (-c) := by
  rw [s.fixed (right_mem_Icc.mpr s.slope.time.1)]
  simp [step]

lemma State.w_cont (s : State ρ G t c u) (d : Data ρ G M) : ContinuousOn u.w (Icc 0 t) :=
  (d.step_cont s.slope c).congr s.fixed

lemma State.Y_deriv (s : State ρ G t c u) (d : Data ρ G M) (hx : x ∈ Ioo 0 t) :
    HasDerivAt u.Y (u.w x) x := by
  apply (prim_deriv s.slope.time.1 (s.w_cont d) hx).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with z hz
  exact s.primitive hz

lemma State.integral (s : State ρ G t c u) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
    (∫ x in a..b, rate ρ G u.w x) = ∫ x in a..b, ρ x * G (u.Y x) := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro x hx
  dsimp
  rw [s.primitive (show x ∈ Icc 0 t from ⟨ha.trans hx.1, hx.2.trans hb⟩)]
  rfl

lemma State.solves (s : State ρ G t 0 u) (d : Data ρ G M) : u.solves ρ G t := by
  have ht := s.slope.time.1
  refine ⟨s.maps, s.w_cont d, fun _ => s.pos, fun _ hx => s.primitive hx,
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp
    (d.anti.intervalIntegrable.mul_continuousOn ?_), ?_⟩
  · rw [uIcc_of_le ht]
    exact d.cont.comp s.cont s.maps
  · intro x hx
    rw [s.fixed hx, step, s.integral hx.1 hx.2 le_rfl, neg_zero, zero_sub]

lemma Data.state (d : Data ρ G M) (ht : t ∈ unit) (s : u.solves ρ G t) :
    State ρ G t 0 u := by
  have H (x) (hx : x ∈ Icc 0 t) : u.w x = step ρ G t 0 u.w x := by
    rw [s.2.2.2.2.2 _ hx, step, neg_zero, zero_sub]
    congr 2
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx.2]
    intro y hy
    dsimp
    rw [s.2.2.2.1 y ⟨hx.1.trans hy.1, hy.2⟩]
    rfl
  refine ⟨⟨ht, s.2.1.intervalIntegrable_of_Icc ht.1, ?_⟩, fun x => s.2.2.2.1 x, fun x => H x⟩
  intro x hx
  refine ⟨(s.2.2.1 x hx).le, ?_⟩
  rw [s.2.2.2.2.2 x hx, exp_le_one_iff, neg_nonpos]
  exact intervalIntegral.integral_nonneg hx.2 fun z hz =>
    mul_nonneg (d.bounds z).1 (d.range _ (s.1 ⟨hx.1.trans hz.1, hz.2⟩)).1.le

lemma Data.restrict (d : Data ρ G M) (s : State ρ G b 0 u) (ht : t ∈ Icc 0 b) :
    let k := ∫ x in t..b, rate ρ G u.w x
    k ∈ Icc 0 ((b-t)*M) ∧ State ρ G t k u := by
  have hi := d.rate_int s.slope
  have hi' := subint hi ht.1 ht.2 le_rfl
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
  refine ⟨⟨intervalIntegral.integral_nonneg ht.2 (fun z hz =>
    (d.rate_bounds s.slope ⟨ht.1.trans hz.1, hz.2⟩).1), ?_⟩,
    ⟨⟨ht.1, ht.2.trans s.slope.time.2⟩, subint s.slope.int le_rfl ht.1 ht.2,
    s.slope.range.mono_left sub⟩, s.primitive.mono sub, ?_⟩
  · simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on ht.2 hi' (intervalIntegrable_const (c := M))
        (fun z hz => (d.rate_bounds s.slope ⟨ht.1.trans hz.1, hz.2⟩).2)
  · intro x hx
    rw [s.fixed (sub hx), step, step, ← intervalIntegral.integral_add_adjacent_intervals
      (subint hi hx.1 hx.2 ht.2) hi']
    congr 1
    ring

lemma State.log_eq (s : State ρ G t c u) (hx : x ∈ Icc 0 t) :
    log (u.w x) = -c - ∫ z in x..t, rate ρ G u.w z := by
  rw [s.fixed hx, step, log_exp]

lemma exp_lip : LipschitzOnWith 1 exp (Iic 0) := by
  apply (convex_Iic (0:ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt)
  intro x hx
  change ‖exp x‖ ≤ (1:ℝ)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos x)]
  exact exp_le_one_iff.mpr hx

lemma State.increment (s : State ρ G t c u) (d : Data ρ G M) :
    (∫ x in (0:ℝ)..t, rate ρ G u.w x * u.w x) = u.w t - u.w 0 := by
  let f : Fn := fun x => -c + ∫ z in t..x, rate ρ G u.w z
  have eq (x) (hx : x ∈ Icc 0 t) : f x = log (u.w x) := by
    unfold f
    rw [s.log_eq hx, intervalIntegral.integral_symm x t, sub_eq_add_neg]
  have hi := d.rate_int s.slope
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => -c) 0 t :=
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  have hf : AbsolutelyContinuousOnInterval f 0 t := hc.add
    (hi.absolutelyContinuousOnInterval_intervalIntegral (c := t) (by simp))
  have hm : MapsTo f (uIcc 0 t) (Iic 0) := by
    rw [uIcc_of_le s.slope.time.1]
    intro x hx
    rw [eq x hx]
    exact log_nonpos (s.pos hx).le (s.slope.range hx).2
  have he (x) (hx : x ∈ Icc 0 t) : (exp ∘ f) x = u.w x := by
    rw [Function.comp_apply, eq x hx, exp_log (s.pos hx)]
  have heq := (exp_lip.comp_absolutelyContinuousOnInterval hm hf).integral_deriv_eq_sub
  rw [he t (right_mem_Icc.mpr s.slope.time.1), he 0 (left_mem_Icc.mpr s.slope.time.1)] at heq
  rw [← heq]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hi.ae_hasDerivAt_integral] with x hx hx'
  have hm' := uIoc_subset_uIcc hx'
  have hd : HasDerivAt f (rate ρ G u.w x) x := (hx hm' t (by simp)).const_add _
  rw [uIcc_of_le s.slope.time.1] at hm'
  rw [((hasDerivAt_exp (f x)).comp x hd).deriv, mul_comm, ← he _ hm']
  rfl

end Sharp.Windows.Variation

