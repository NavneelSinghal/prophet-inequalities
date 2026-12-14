module

public import ProphetSecretary.Proofs.Windows.VariationState

/-! Compare two solutions via the cancellation in win:variation. The integral of
`ρ G(Y) Y'` is an average of primitives of G at the stopped positions.
Consequently the change in w is monotone in the whole path Y. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Variation
open Percentile

variable {ρ G w z : Fn} {M t c a b x y : ℝ} {u v : Cut}

def IsTail (ρ : Fn) := ∃ Q, Measurable Q ∧ ρ = Length.tail Q

def stop (t x : ℝ) := max 0 (min t x)

lemma stop_mem (ht : 0 ≤ t) (x : ℝ) : stop t x ∈ Icc 0 t :=
  ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩

lemma stop_eq (hx : x ∈ Icc 0 t) : stop t x = x :=
  by rw [stop, min_eq_right hx.2, max_eq_right hx.1]

lemma stop_cont (t : ℝ) : Continuous (stop t) :=
  continuous_const.max (continuous_const.min continuous_id')

lemma int_stop {Q : Fn} (ht : 0 ≤ t) (hQ : Measurable Q) (hw : ContinuousOn w (Icc 0 t)) :
    Integrable (fun r => w (stop t (Q r))) uniform := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  exact (integrable_const B).mono'
    (((hw.comp_continuous (stop_cont t) (stop_mem ht)).measurable.comp hQ).aestronglyMeasurable)
    (ae_of_all _ fun r => hB _ (stop_mem ht _))

lemma Data.prim_G (d : Data ρ G M) : ContinuousOn (prim G) unit := by
  have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume)
    (a := 0) (b := 1) (f := G) (by rw [uIcc_of_le zero_le_one]; exact d.cont.integrableOn_Icc)
  rw [uIcc_of_le zero_le_one] at hc
  exact hc

lemma Data.prim_G_mono (d : Data ρ G M) : MonotoneOn (prim G) unit := by
  intro x hx y hy hxy
  refine intervalIntegral.integral_mono_interval le_rfl hx.1 hxy ?_
    ((d.cont.mono (Icc_subset_Icc le_rfl hy.2)).intervalIntegrable_of_Icc hy.1)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  exact (d.range z ⟨hz.1.le, hz.2.trans hy.2⟩).1.le

lemma State.stopped (s : State ρ G t c u) (d : Data ρ G M)
    {Q : Fn} (hq : Measurable Q) (he : ρ = Length.tail Q) :
    u.w t - u.w 0 = ∫ r, prim G (u.Y (stop t (Q r))) ∂uniform := by
  have ht := s.slope.time.1
  let f := (G ∘ u.Y) * u.w
  have hf : ContinuousOn f (Icc 0 t) := (d.cont.comp s.cont s.maps).mul (s.w_cont d)
  have hc := hf.comp_continuous (stop_cont t) (stop_mem ht)
  rw [← s.increment d]
  refine Eq.trans ?_ ((Length.tail_integral hq hc ht).trans ?_)
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    intro x hx
    dsimp [rate, f]
    rw [stop_eq hx, ← s.primitive hx, ← he]
    ring
  · apply integral_congr_ae
    refine ae_of_all _ fun r => ?_
    let x := stop t (Q r)
    have hx : x ∈ Icc 0 t := stop_mem ht _
    change (∫ z in (0:ℝ)..x, (f ∘ stop t) z) = ∫ y in (0:ℝ)..u.Y x, G y
    have hu : uIcc 0 x ⊆ Icc 0 t := by
      rw [uIcc_of_le hx.1]
      exact Icc_subset_Icc le_rfl hx.2
    have sub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (g := G) (f' := u.w) (s.cont.mono hu) (by
        rw [min_eq_left hx.1, max_eq_right hx.1]
        exact fun z hz => s.Y_deriv d ⟨hz.1, hz.2.trans_le hx.2⟩) (by
        rw [min_eq_left hx.1, max_eq_right hx.1]
        exact fun z hz => (s.pos ⟨hz.1.le, hz.2.le.trans hx.2⟩).le)
    rw [s.zero] at sub
    refine Eq.trans ?_ sub
    apply intervalIntegral.integral_congr
    exact fun z hz => congrArg f (stop_eq (hu hz))

structure Pair (ρ G : Fn) (t c : ℝ) (u v : Cut) : Prop where
  left : State ρ G t 0 u
  right : State ρ G t c v
  nonneg : 0 ≤ c
  le : ∀ x ∈ Icc 0 t, v.w x ≤ u.w x

lemma pair_of_dom (hu : State ρ G t 0 u) (hd : Dominates ρ G t 0 u)
    (hv : State ρ G t c v) (hc : 0 ≤ c) : Pair ρ G t c u v := by
  refine ⟨hu, hv, hc, hd v.w hv.slope ?_⟩
  intro x hx
  rw [hv.fixed hx]
  exact exp_le_exp.mpr (sub_le_sub (neg_le_neg hc) le_rfl)

lemma Pair.Y_le (p : Pair ρ G t c u v) (hx : x ∈ Icc 0 t) : v.Y x ≤ u.Y x := by
  rw [p.left.primitive hx, p.right.primitive hx]
  exact prim_mono p.right.slope p.left.slope p.le hx

lemma Pair.initial (p : Pair ρ G t c u v) (d : Data ρ G M) (hρ : IsTail ρ) :
    u.w 0 - v.w 0 ≤ c := by
  obtain ⟨Q,hq,he⟩ := hρ
  have inc : v.w t - v.w 0 ≤ u.w t - u.w 0 := by
    rw [p.left.stopped d hq he, p.right.stopped d hq he]
    have ht := p.left.slope.time.1
    exact integral_mono
      (int_stop ht hq (d.prim_G.comp p.right.cont p.right.maps))
      (int_stop ht hq (d.prim_G.comp p.left.cont p.left.maps))
      fun r => d.prim_G_mono (p.right.maps (stop_mem ht _))
        (p.left.maps (stop_mem ht _)) (p.Y_le (stop_mem ht _))
  rw [p.left.terminal, p.right.terminal, neg_zero, exp_zero] at inc
  linarith [add_one_le_exp (-c)]

def diff (u v : Cut) (x : ℝ) := log (u.w x) - log (v.w x)

lemma Pair.anti (p : Pair ρ G t c u v) (d : Data ρ G M) :
    AntitoneOn (diff u v) (Icc 0 t) := by
  intro x hx y hy hxy
  have int1 := d.rate_int p.left.slope
  have int2 := d.rate_int p.right.slope
  have l := subint int1 hx.1 hxy hy.2
  have r := subint int2 hx.1 hxy hy.2
  have h := intervalIntegral.integral_mono_on hxy l r (by
    intro z hz
    have hz' : z ∈ Icc 0 t := ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
    exact mul_le_mul_of_nonneg_left (d.dec (p.right.slope.maps hz')
      (p.left.slope.maps hz') (prim_mono p.right.slope p.left.slope p.le hz')) (d.bounds z).1)
  rw [diff, diff, p.left.log_eq hx, p.left.log_eq hy, p.right.log_eq hx,
    p.right.log_eq hy, ← intervalIntegral.integral_add_adjacent_intervals l
      (subint int1 hy.1 hy.2 le_rfl), ← intervalIntegral.integral_add_adjacent_intervals r
      (subint int2 hy.1 hy.2 le_rfl)]
  linarith

lemma Pair.diff_lower (p : Pair ρ G t c u v) (d : Data ρ G M) (hx : x ∈ Icc 0 t) :
    c ≤ diff u v x := by
  refine le_trans ?_ (p.anti d hx (right_mem_Icc.mpr p.left.slope.time.1) hx.2)
  rw [diff, p.left.terminal, p.right.terminal, log_exp, log_exp]
  linarith

lemma Pair.slope_diff (p : Pair ρ G t c u v) (d : Data ρ G M) (hρ : IsTail ρ)
    (hc : c ≤ M) (hx : x ∈ Icc 0 t) : u.w x - v.w x ≤ c / exp (-2*M) := by
  have ht := p.left.slope.time
  have h0 := left_mem_Icc.mpr ht.1
  have lower : exp (-2*M) ≤ v.w 0 := by
    rw [p.right.fixed h0, step, exp_le_exp]
    have h := intervalIntegral.integral_mono_on ht.1 (d.rate_int p.right.slope)
      (intervalIntegrable_const (c := M)) (fun _ hz => (d.rate_bounds p.right.slope hz).2)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
    linarith [mul_le_of_le_one_left d.pos.le ht.2]
  calc
    _ ≤ diff u v x := by
      have h := exp_lip.dist_le_mul _
        (show log (u.w x) ∈ Iic 0 from log_nonpos (p.left.pos hx).le (p.left.slope.range hx).2) _
        (show log (v.w x) ∈ Iic 0 from log_nonpos (p.right.pos hx).le (p.right.slope.range hx).2)
      rw [NNReal.coe_one, one_mul, exp_log (p.left.pos hx), exp_log (p.right.pos hx),
        Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (p.le x hx)),
        abs_of_nonneg (sub_nonneg.mpr (log_le_log (p.right.pos hx) (p.le x hx)))] at h
      exact h
    _ ≤ diff u v 0 := p.anti d h0 hx hx.1
    _ ≤ (u.w 0 - v.w 0) / v.w 0 := by
      rw [diff, ← log_div (p.left.pos h0).ne' (p.right.pos h0).ne',
        sub_div, div_self (p.right.pos h0).ne']
      exact log_le_sub_one_of_pos (div_pos (p.left.pos h0) (p.right.pos h0))
    _ ≤ _ := (div_le_div_of_nonneg_right (p.initial d hρ) (p.right.pos h0).le).trans
      (div_le_div_of_nonneg_left p.nonneg (exp_pos _) lower)

end Sharp.Windows.Variation

