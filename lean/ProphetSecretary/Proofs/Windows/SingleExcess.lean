module

public import ProphetSecretary.Proofs.Windows.SingleConstant

/-! The excess over the constant tail. The lower bound involving ω
holds almost everywhere in the y coordinate for each fixed x.
To evaluate it on a graph, use the derivative of the primitive of y W(y).
Its exceptional set is independent of x, including at the endpoints of
the intervals in the hypothesis on ω. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Single
open Percentile Variation

variable {ρ G w z : Fn} {M t c a b x y : ℝ} {u v : Cut}

variable {D L : Fn} {p : Weights} {g Y : ℝ}

lemma primitive_lower (h : IntervalIntegrable w volume 0 1) (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) (hl : ∀ᵐ z ∂volume.restrict (Icc a b), c ≤ w z)
    (hx : x ∈ Icc a b) (hd : HasDerivAt (prim w) (w x) x) : c ≤ w x := by
  let f z := prim w z - c*z
  have hm : MonotoneOn f (Icc a b) := by
    intro y hy z hz hyz
    have hy' := ha.trans hy.1
    have hz' := hz.2.trans hb
    have H := intervalIntegral.integral_mono_ae_restrict hyz
      (intervalIntegrable_const (c := c)) (subint h hy' hyz hz')
      (ae_mono (Measure.restrict_mono (Icc_subset_Icc hy.1 hz.2) le_rfl) hl)
    rw [intervalIntegral.integral_const,smul_eq_mul,← intervalIntegral.integral_interval_sub_left
      (subint h le_rfl (hy'.trans hyz) hz') (subint h le_rfl hy' (hyz.trans hz'))] at H
    unfold f prim
    linarith
  have H := hm.derivWithin_nonneg (x := x)
  have he : HasDerivAt f (w x - c) x := by
    have h' := hd.sub ((hasDerivAt_id' x).const_mul c)
    rw [mul_one] at h'
    exact h'
  rw [he.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab _ hx)] at H
  exact sub_nonneg.mp H

lemma weighted_W (hp : p.valid g) :
    ∀ᵐ y : ℝ, y ∈ unit → HasDerivAt (prim (fun z => z*p.W z)) (y*p.W y) y := by
  have hi : IntervalIntegrable (fun z => z * p.W z) volume 0 1 :=
    (W_int hp).continuousOn_mul continuousOn_id
  filter_upwards [hi.ae_hasDerivAt_integral] with y hy hy'
  rw [uIcc_of_le zero_le_one] at hy
  exact hy hy' 0 (left_mem_Icc.mpr zero_le_one)

namespace Joint
variable (j : Joint ρ G M t u D L)
include j

lemma omega_lower (hp : p.valid g) (hg : g ∈ Ioo (0:ℝ) 1)
    (hb : ∀ x ∈ Icc 0 t, u.Y x ∈ Icc ((1-g)*x) x) :
    ∀ᵐ x ∂volume.restrict (Icc 0 t), p.ω x ≤ p.W (u.Y x) * D x := by
  filter_upwards [j.state.pull j.data (weighted_W hp),in_open t] with x hd hx
  have hx' := Ioo_subset_Icc_self hx
  have hu : x ∈ unit := ⟨hx'.1,hx'.2.trans j.ht.2⟩
  have hw := hp.2.2.2.2.2.2.2.2.2.2 x hu
  have hi : IntervalIntegrable (fun z => z * p.W z) volume 0 1 :=
    (Variation.W_int hp).continuousOn_mul continuousOn_id
  have H := primitive_lower hi (mul_nonneg (sub_nonneg.mpr hg.2.le) hx.1.le)
    (by nlinarith [mul_pos hg.1 hx.1]) hu.2 hw (hb x hx') hd
  rw [mul_comm (p.W _)]
  exact H.trans (mul_le_mul_of_nonneg_right (j.Dlow hx') (W_pos hp (j.state.maps hx')))

lemma excess (hp : p.valid g) (hg : g ∈ Ioo (0:ℝ) 1)
    (hb : ∀ x ∈ Icc 0 t, u.Y x ∈ Icc ((1-g)*x) x) :
    (∫ x in (0:ℝ)..t, p.ω x*(ρ x-ρ t)) ≤
      (∫ x in (0:ℝ)..t, integrand ρ p.W u D x) -
        ρ t * ∫ x in (0:ℝ)..t, p.W (u.Y x) * D x := by
  have hc := j.cost_int hp
  have hi : IntervalIntegrable (integrand ρ p.W u D) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le j.ht.1] at hc ⊢
    have H : integrand ρ p.W u D = fun x => ρ x * (p.W (u.Y x) * D x) := by
      ext x; rw [integrand,mul_assoc]
    rw [H]
    exact Integrable.bdd_mul (c := 1) hc j.data.anti.measurable.aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (j.data.bounds x).1]
        exact (j.data.bounds x).2)
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub hi (hc.const_mul _),
    intervalIntegral.integral_of_le j.ht.1,intervalIntegral.integral_of_le j.ht.1,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc]
  refine integral_mono_of_nonneg ?_
    ((intervalIntegrable_iff_integrableOn_Icc_of_le j.ht.1).mp (hi.sub (hc.const_mul _))) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact mul_nonneg (hp.2.2.2.2.2.2.2.2.2.1 x ⟨hx.1,hx.2.trans j.ht.2⟩).2.2
      (sub_nonneg.mpr (j.data.anti hx.2))
  · filter_upwards [j.omega_lower hp hg hb,ae_restrict_mem measurableSet_Icc] with x h hx
    exact (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (j.data.anti hx.2))).trans_eq
      (by dsimp [integrand]; ring)

lemma comparison (hp : p.valid g) (hg : g ∈ Ioo (0:ℝ) 1)
    (hl : ∀ z ∈ unit, g ≤ p.L z ∧ p.L z ≤ G z)
    (hb : ∀ x ∈ Icc 0 t, u.Y x ∈ Icc ((1-g)*x) x) :
    ρ t * (p.H (u.Y t) - G (u.Y t)*(∫ x in (0:ℝ)..t, integrand ρ p.W u D x)) ≤
      contributionBound p ρ t (u.Y t) := by
  have hL : Positive p.L (ρ t) (u.Y t) := ⟨hp.1.1,j.hb,j.hy,
    fun z hz => hg.1.trans_le (hl z hz).1,fun z hz =>
      (j.zpos hz).trans_le (zeta_le j.data.cont hp.1.1 (fun _ hx => (hl _ hx).2) j.hb j.hy hz)⟩
  have hK := (j.constant hp).trans (j.positive.K_le hL (fun _ hz => (hl _ hz).2) hp)
  have he := j.excess hp hg hb
  have h₀ : 0 ≤ ∫ x in (0:ℝ)..t, p.ω x * (ρ x - ρ t) :=
    intervalIntegral.integral_nonneg j.ht.1 fun x hx =>
      mul_nonneg (hp.2.2.2.2.2.2.2.2.2.1 x ⟨hx.1,hx.2.trans j.ht.2⟩).2.2
        (sub_nonneg.mpr (j.data.anti hx.2))
  have hsub := (mul_le_mul_of_nonneg_right (hl _ j.hy).2 h₀).trans
    (mul_le_mul_of_nonneg_left he (j.data.range _ j.hy).1.le)
  unfold contributionBound
  rw [mul_assoc (ρ t) (p.L _),← mul_sub]
  apply mul_le_mul_of_nonneg_left _ j.hb
  linarith

end Joint

end Sharp.Windows.Single
