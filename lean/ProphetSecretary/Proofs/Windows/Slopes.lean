module

public import ProphetSecretary.Proofs.Windows.Parametrize

/-! Convexity needed for win:order, parametrized by κ. The supporting
slope in ξ = -log(1-π) is -γ, where γ = (1-π)D / (dπ/dκ). -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Profile

def gamma (y b : ℝ) (E : Fn) (z k : ℝ) :=
  (1-P y b E z k) * D y E k / speed y b E z k

namespace Envelope
variable {y b k z : ℝ} {E : Fn} (h : Envelope y b E)
include h

lemma factor_low (hk : safe E k) (hz : z ≤ P y b E z k) :
    1 - P y b E z k * (1-y) ≤ factor y b E z k := by
  have hp : 0 ≤ P y b E z k := mul_nonneg hk.1.le (exp_pos _).le
  have hv : b * value y E z k ≤ P y b E z k * (1-y) := by
    rcases le_total (value y E z k) 0 with hv | hv
    · exact (mul_nonpos_of_nonneg_of_nonpos h.rate_pos.le hv).trans
        (mul_nonneg hp (sub_nonneg.mpr h.height.2.le))
    have hpk : P y b E z k ≤ k :=
      mul_le_of_le_one_right hk.1.le (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.rate_pos.le) hv))
    refine (mul_le_of_le_one_left hv h.rate_le).trans ?_
    unfold value
    linarith only [hz,h.J_lower hk,mul_le_mul_of_nonneg_left hpk h.height.1.le]
  exact le_trans (by linarith only [hv]) (add_one_le_exp _)

/-- The estimate after win.tex:503. Using E(0) ≤ 2.4 y and b ≤ 1
together gives the same estimate throughout the interval. -/
lemma slope_bound (hk : safe E k) (hz : z ≤ P y b E z k) (hp : P y b E z k ≤ 1) :
    (1-P y b E z k)*2.4*D y E k ≤ 2*b*D y E k + factor y b E z k := by
  let p := P y b E z k
  let e := factor y b E z k
  have he : 0 < e := exp_pos _
  have hp0 : 0 ≤ p := (mul_pos hk.1 he).le
  have h0 := h.slope 0 h.zero y ⟨h.height.1.le,le_rfl⟩
  rw [h.endpoint, sub_zero, sub_zero] at h0
  have h1 : (1-p)*2.4*y ≤ 2*b*y + e*(1-k*E 0) := by
    have eq : e * k = p := mul_comm _ _
    have h2 := h.factor_low hk hz
    change 1 - p*(1-y) ≤ e at h2
    rw [mul_sub e, mul_one, ← mul_assoc e, eq]
    linarith only [h2, mul_le_mul_of_nonneg_left h0 hp0,
      mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr h.height.2.le),
      mul_le_mul_of_nonneg_right h.rate_lower.le h.height.1.le]
  have h3 := (le_div_iff₀ (h.den hk h.zero)).mp (h.D_upper hk)
  have he' := mul_le_mul_of_nonneg_left h3 he.le
  apply le_of_mul_le_mul_right _ h.height.1
  linarith only [mul_le_mul_of_nonneg_right h1 (h.D_pos hk).le,
    he']

lemma speed_deriv (hk : safe E k) :
    HasDerivAt (speed y b E z)
      (factor y b E z k * (2*b*D y E k+k*b^2*D y E k^2+k*b*D₂ y E k)) k := by
  convert (h.factor_deriv (z := z) hk).mul
    ((((hasDerivAt_id' k).mul_const b).mul (h.D_deriv hk)).const_add 1) using 1
  · rfl
  · simp only [Pi.mul_apply]
    ring

omit h in
private lemma numerator {e p d d' s b k : ℝ}
    (he : 0 < e) (hk : 0 < k) (hd : 0 < d) (hp : p ≤ 1)
    (hp' : p = k*e) (hs : s = e*(1+k*b*d))
    (h1 : (1-p)*2.4*d ≤ 2*b*d + e) (h2 : d' ≤ 2.4*d^2) :
    (-s*d+(1-p)*d')*s-(1-p)*d*(e*(2*b*d+k*b^2*d^2+k*b*d')) ≤ 0 := by
  rw [hs, hp']
  have cut : (1-p)*d'-2*b*d^2-e*d-k*b^2*d^3 ≤ 0 := by
    linarith only [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hp),
      mul_le_mul_of_nonneg_right h1 hd.le, show 0 ≤ k*b^2*d^3 by positivity]
  rw [hp'] at cut
  convert mul_nonpos_of_nonneg_of_nonpos he.le cut using 1
  ring

lemma gamma_deriv (hk : safe E k) (hz : z ≤ P y b E z k) (hp : P y b E z k ≤ 1) :
    ∃ r ≤ 0, HasDerivAt (gamma y b E z) r k := by
  have h' := (((h.P_deriv (z := z) hk).const_sub 1).mul (h.D_deriv hk)).div
    (h.speed_deriv (z := z) hk) (h.speed_pos hk).ne'
  refine ⟨_, ?_, h'⟩
  exact div_nonpos_of_nonpos_of_nonneg (numerator (e := factor y b E z k) (exp_pos _) hk.1
    (h.D_pos hk) hp rfl rfl (h.slope_bound hk hz hp) (h.D₂_upper hk)) (sq_nonneg _)

lemma gamma_anti (z : ℝ) : AntitoneOn (gamma y b E z)
    {k | safe E k ∧ z ≤ P y b E z k ∧ P y b E z k < 1} := by
  intro a ha c hc hac
  have hd (t : ℝ) (ht : t ∈ Icc a c) : ∃ r ≤ 0, HasDerivAt (gamma y b E z) r t := by
    have ht' := h.safe_between ha.1 hc.1 ht
    have hm := (h.P_strict z).monotoneOn
    exact h.gamma_deriv ht' (ha.2.1.trans (hm ha.1 ht' ht.1))
      ((hm ht' hc.1 ht.2).trans hc.2.2.le)
  suffices AntitoneOn (gamma y b E z) (Icc a c) from
    this ⟨le_rfl,hac⟩ ⟨hac,le_rfl⟩ hac
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact fun t ht => (hd t ht).choose_spec.2.continuousAt.continuousWithinAt
  · exact fun t ht => (hd t (interior_subset ht)).choose_spec.2.differentiableAt.differentiableWithinAt
  · intro t ht
    obtain ⟨r, hr, he⟩ := hd t (interior_subset ht)
    exact he.deriv.trans_le hr

end Envelope
end Sharp.Windows.Profile
