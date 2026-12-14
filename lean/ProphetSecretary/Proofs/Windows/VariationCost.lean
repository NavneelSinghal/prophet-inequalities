module

public import ProphetSecretary.Proofs.Windows.VariationLinear

/-! Estimates for a moving terminal time. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Variation
open Percentile

variable {ρ G w z : Fn} {M t c a b x y : ℝ} {u v : Cut}

lemma abs_int (hab : a ≤ b) (h : ∀ x ∈ Icc a b, |w x| ≤ M) :
    |∫ x in a..b, w x| ≤ M*(b-a) := by
  have H := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := w) (C := M) (by
      intro x hx
      rw [Real.norm_eq_abs]
      apply h
      simpa only [uIcc_of_le hab] using uIoc_subset_uIcc hx)
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at H

lemma prim_bound (hw : IntervalIntegrable w volume 0 t)
    (h : ∀ x ∈ Icc 0 t, |w x| ≤ M) : Bound (prim w) 0 t M := by
  intro x hx y hy hxy
  unfold prim
  rw [intervalIntegral.integral_interval_sub_left (subint hw le_rfl hy.1 hy.2)
    (subint hw le_rfl hx.1 hx.2)]
  exact abs_int hxy fun z hz => h z ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩

lemma State.bound (s : State ρ G t c u) : Bound u.Y 0 t 1 := by
  intro x hx y hy hxy
  rw [s.primitive hx, s.primitive hy]
  refine prim_bound s.slope.int ?_ x hx y hy hxy
  intro z hz
  rw [abs_of_pos (s.pos hz)]
  exact (s.slope.range hz).2

def C (M : ℝ) := (exp (-2*M))⁻¹
lemma Cpos (M : ℝ) : 0 < C M := inv_pos.mpr (exp_pos _)

lemma Pair.bound (p : Pair ρ G t c u v) (d : Data ρ G M) (hρ : IsTail ρ) (hc : c ≤ M) :
    Bound (u.Y - v.Y) 0 t (c*C M) := by
  have eq (z) (hz : z ∈ Icc 0 t) : (u.Y - v.Y) z = prim (u.w - v.w) z := by
    rw [Pi.sub_apply, p.left.primitive hz, p.right.primitive hz, prim, prim, prim]
    exact (intervalIntegral.integral_sub (subint p.left.slope.int le_rfl hz.1 hz.2)
      (subint p.right.slope.int le_rfl hz.1 hz.2)).symm
  intro x hx y hy hxy
  rw [eq x hx, eq y hy]
  refine prim_bound (p.left.slope.int.sub p.right.slope.int) ?_ x hx y hy hxy
  intro z hz
  rw [abs_of_nonneg (sub_nonneg.mpr (p.le _ hz)), C, ← div_eq_mul_inv]
  exact p.slope_diff d hρ hc hz

lemma Pair.dist (p : Pair ρ G t c u v) (d : Data ρ G M) (hρ : IsTail ρ) (hc : c ≤ M)
    (hx : x ∈ Icc 0 t) : |u.Y x - v.Y x| ≤ c*C M := by
  have h := p.bound d hρ hc 0 (left_mem_Icc.mpr p.left.slope.time.1) x hx hx.1
  simp only [Pi.sub_apply, p.left.zero, p.right.zero, sub_zero] at h
  exact h.trans (mul_le_of_le_one_right (mul_nonneg p.nonneg (Cpos _).le)
    (hx.2.trans p.left.slope.time.2))

variable {f : ℝ → Cut} {p : Weights} {g : ℝ}

lemma W_bound (hp : p.valid g) : ∃ K, 0 ≤ K ∧ ∀ x ∈ unit, |p.W x| ≤ K := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hp.1.1.mul hp.2.1.1)
  refine ⟨|K|,abs_nonneg _,?_⟩
  intro x hx
  obtain ⟨hχ,hW,_⟩ := hp.2.2.2.2.2.2.2.2.2.1 x hx
  rw [abs_of_nonneg hW.1]
  have h := hK x hx
  rw [Real.norm_eq_abs] at h
  rw [mul_assoc] at hW
  exact hW.2.trans ((le_abs_self _).trans (by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hχ.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hχ.1)).trans
      (h.trans (le_abs_self _))))

lemma W_int (hp : p.valid g) : IntervalIntegrable p.W volume 0 1 := by
  obtain ⟨K,_,hK⟩ := W_bound hp
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
    ((integrable_const K).mono' hp.2.2.2.2.1.2.aestronglyMeasurable ?_)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact (Real.norm_eq_abs _).trans_le (hK x hx)

lemma H_lip (hp : p.valid g) : ∃ K, LipschitzOnWith K p.H unit := by
  obtain ⟨K,h,hK⟩ := W_bound hp
  exact ⟨_,(prim_bound (W_int hp) hK).lip h⟩

def charge (ρ w : Fn) (u : Cut) (x : ℝ) := ρ x * w (u.Y x)

lemma State.charge_int (s : State ρ G t c u) (d : Data ρ G M) (h : ContinuousOn w unit) :
    IntervalIntegrable (charge ρ w u) volume 0 t :=
  d.anti.intervalIntegrable.mul_continuousOn (by
    rw [uIcc_of_le s.slope.time.1]
    exact h.comp s.cont s.maps)

lemma FamilyState.pair (s : FamilyState ρ G f) (d : Data ρ G M)
    (hb : b ∈ unit) (ht : t ∈ Icc 0 b) :
    let k := ∫ x in t..b, rate ρ G (f b).w x
    k ≤ (b-t)*M ∧ k ≤ M ∧ Pair ρ G t k (f t) (f b) := by
  have ht' : t ∈ unit := ⟨ht.1,ht.2.trans hb.2⟩
  obtain ⟨hk,hr⟩ := d.restrict (s.state b hb) ht
  exact ⟨hk.2, hk.2.trans (mul_le_of_le_one_left d.pos.le
    ((sub_le_self _ ht.1).trans hb.2)), pair_of_dom (s.state t ht') (s.dom t ht') hr hk.1⟩

lemma FamilyState.Y_dist (s : FamilyState ρ G f) (d : Data ρ G M) (hρ : IsTail ρ)
    (hb : b ∈ unit) (ht : t ∈ Icc 0 b) (hx : x ∈ Icc 0 t) :
    |(f t).Y x - (f b).Y x| ≤ (b-t)*M*C M := by
  obtain ⟨h,hM,hp⟩ := s.pair d hb ht
  exact (hp.dist d hρ hM hx).trans (mul_le_mul_of_nonneg_right h (Cpos _).le)

lemma FamilyState.cost_AC (s : FamilyState ρ G f) (d : Data ρ G M) (hρ : IsTail ρ)
    (hp : p.valid g) : AbsolutelyContinuousOnInterval (contribution p ρ f) 0 1 := by
  obtain ⟨K,hK⟩ := H_lip hp
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hK.continuousOn
  have hM := d.pos
  have hC := Cpos M
  have h : Bound (contribution p ρ f) 0 1 (|B| + K*M*C M) := by
    intro x hx y hy hxy
    have sx := s.state x hx
    have sy := s.state y hy
    have hi := sy.charge_int d hK.continuousOn
    have hl := subint hi le_rfl hx.1 hxy
    change |(∫ z in (0:ℝ)..y, charge ρ p.H (f y) z) -
      (∫ z in (0:ℝ)..x, charge ρ p.H (f x) z)| ≤ _
    rw [← intervalIntegral.integral_add_adjacent_intervals hl (subint hi hx.1 hxy le_rfl),
      add_comm, add_sub_assoc, ← intervalIntegral.integral_sub hl
        (sx.charge_int d hK.continuousOn), add_mul]
    refine (abs_add_le _ _).trans (add_le_add (abs_int hxy ?_) ?_)
    · intro z hz
      have h := hB _ (sy.maps ⟨hx.1.trans hz.1, hz.2⟩)
      rw [Real.norm_eq_abs] at h
      rw [charge, abs_mul, abs_of_nonneg (d.bounds z).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (d.bounds z).2).trans (h.trans (le_abs_self _))
    · have hpos : 0 ≤ K*M*C M*(y-x) := mul_nonneg (by positivity) (sub_nonneg.mpr hxy)
      refine le_trans (abs_int (M := K*M*C M*(y-x)) hx.1 ?_) ?_
      · intro z hz
        rw [charge, charge, ← mul_sub, abs_mul, abs_of_nonneg (d.bounds z).1, abs_sub_comm]
        have hlip := hK.dist_le_mul _ (sx.maps hz) _ (sy.maps ⟨hz.1,hz.2.trans hxy⟩)
        rw [Real.dist_eq, Real.dist_eq] at hlip
        refine (mul_le_of_le_one_left (abs_nonneg _) (d.bounds z).2).trans
          (hlip.trans ((mul_le_mul_of_nonneg_left (s.Y_dist d hρ hy ⟨hx.1,hxy⟩ hz)
            K.coe_nonneg).trans_eq ?_))
        ring
      · rw [sub_zero]
        exact mul_le_of_le_one_right hpos hx.2
  have H := h.lip (by positivity)
  rw [← uIcc_of_le zero_le_one] at H
  exact H.absolutelyContinuousOnInterval

lemma to_ac (h : AbsolutelyContinuousOnInterval w 0 1) : ac w 1 := by
  refine ⟨deriv w,(intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
    h.intervalIntegrable_deriv, ?_⟩
  intro x hx
  have hx' : AbsolutelyContinuousOnInterval w 0 x := h.mono (by
    rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl hx.2)
  rw [hx'.integral_deriv_eq_sub]
  ring

end Sharp.Windows.Variation
