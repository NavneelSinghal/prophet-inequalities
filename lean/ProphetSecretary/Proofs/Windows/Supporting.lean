module

public import ProphetSecretary.Proofs.Windows.Slopes

/-! The supporting line of win:order. The derivative of the sum of
the curve value and γξ vanishes at the support point and changes sign
there by the monotonicity of γ. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Profile

def xi (p : ℝ) := -log (1-p)
def supported (y b : ℝ) (E : Fn) (z g k : ℝ) :=
  value y E z k + g * xi (P y b E z k)
def region (y b : ℝ) (E : Fn) (z : ℝ) :=
  {k | safe E k ∧ z ≤ P y b E z k ∧ P y b E z k < 1}

namespace Envelope
variable {y b k z : ℝ} {E : Fn} (h : Envelope y b E)
include h

lemma supported_deriv (g : ℝ) (hk : k ∈ region y b E z) :
    HasDerivAt (supported y b E z g)
      ((g - gamma y b E z k) * (speed y b E z k / (1 - P y b E z k))) k := by
  have hp := sub_pos.mpr hk.2.2
  have hs := h.speed_pos (z := z) hk.1
  have hd := (((h.P_deriv (z := z) hk.1).const_sub 1).log hp.ne').neg
  convert ((h.J_deriv hk.1).const_sub z).add (hd.const_mul g) using 1
  · rfl
  · unfold gamma
    field_simp
    ring

lemma support_slope (g : ℝ) {a c : ℝ} (ha : a ∈ region y b E z)
    (hc : c ∈ region y b E z) (hac : a < c) :
    ∃ t ∈ Ioo a c, ∃ d > 0, supported y b E z g c - supported y b E z g a =
      (g - gamma y b E z t)*d ∧ t ∈ region y b E z := by
  have hr (t : ℝ) (ht : t ∈ Icc a c) : t ∈ region y b E z := by
    have ht' := h.safe_between ha.1 hc.1 ht
    have hm := (h.P_strict z).monotoneOn
    exact ⟨ht',ha.2.1.trans (hm ha.1 ht' ht.1),(hm ht' hc.1 ht.2).trans_lt hc.2.2⟩
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (supported y b E z g)
    (fun t => (g - gamma y b E z t) * (speed y b E z t / (1 - P y b E z t))) hac
    (fun t ht => (h.supported_deriv g (hr t ht)).continuousAt.continuousWithinAt)
    (fun t ht => h.supported_deriv g (hr t (Ioo_subset_Icc_self ht)))
  have ht' := hr t (Ioo_subset_Icc_self ht)
  exact ⟨t,ht,_,mul_pos (div_pos (h.speed_pos ht'.1) (sub_pos.mpr ht'.2.2)) (sub_pos.mpr hac),
    by rw [← mul_assoc]; exact ((eq_div_iff (sub_pos.mpr hac).ne').mp he).symm,ht'⟩

lemma supporting {a c : ℝ} (ha : a ∈ region y b E z) (hc : c ∈ region y b E z) :
    supported y b E z (gamma y b E z a) a ≤ supported y b E z (gamma y b E z a) c := by
  rcases lt_trichotomy a c with hlt | rfl | hgt
  · obtain ⟨t,ht,d,hd,he,ht'⟩ := h.support_slope (gamma y b E z a) ha hc hlt
    rw [← sub_nonneg,he]
    exact mul_nonneg (sub_nonneg.mpr (h.gamma_anti z ha ht' ht.1.le)) hd.le
  · exact le_rfl
  · obtain ⟨t,ht,d,hd,he,ht'⟩ := h.support_slope (gamma y b E z a) hc ha hgt
    rw [← sub_nonpos,he]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h.gamma_anti z ht' ha ht.2.le)) hd.le

lemma value_live (hk : safe E k) :
    Live y b E z (P y b E z k) (value y E z k) := by
  let e := factor y b E z k
  have hp : 0 < e := exp_pos _
  have he (t : ℝ) : e - P y b E z k * E t = e * (1-k*E t) := by
    unfold P e
    ring
  refine ⟨fun t ht => (mul_pos hp (h.den hk ht)).trans_eq (he t).symm, ?_⟩
  have hh (t : ℝ) : P y b E z k / (e - P y b E z k * E t) = k/(1-k*E t) := by
    rw [he, P, ← show e = factor y b E z k from rfl, mul_comm k e, mul_div_mul_left _ _ hp.ne']
  change value y E z k + (∫ t in (0:ℝ)..y, P y b E z k / (e - P y b E z k * E t)) ≤ z
  simp_rw [hh]
  exact (sub_add_cancel _ _).le

lemma value_max (hk : safe E k) {p v : ℝ} (hp : 0 < p) (he : P y b E z k = p)
    (hv : Live y b E z p v) : v ≤ value y E z k := by
  let e := exp (-b*v)
  let a := p/e
  have he' : 0 < e := exp_pos _
  have ha : safe E a := by
    refine ⟨div_pos hp he', ?_⟩
    rw [show a = p/e from rfl, div_mul_eq_mul_div, div_lt_one he']
    exact sub_pos.mp (hv.1 0 h.zero)
  have heq (t : ℝ) : a/(1-a*E t) = p/(e-p*E t) := by
    unfold a
    rw [div_mul_eq_mul_div, one_sub_div he'.ne', div_div_div_cancel_right₀ he'.ne']
  have hJ : v ≤ value y E z a := by
    unfold value J
    simp_rw [heq]
    exact le_sub_iff_add_le.mpr hv.2
  have hpa : P y b E z a ≤ p := by
    have h' : factor y b E z a ≤ e :=
      exp_le_exp.mpr (mul_le_mul_of_nonpos_left hJ (neg_nonpos.mpr h.rate_pos.le))
    exact (mul_le_mul_of_nonneg_left h' ha.1.le).trans_eq (div_mul_cancel₀ _ he'.ne')
  have hak := ((h.P_strict z).le_iff_le ha hk).mp (hpa.trans_eq he.symm)
  have hle : factor y b E z k ≤ e := by
    apply le_of_mul_le_mul_left _ hk.1
    exact he.le.trans ((div_le_iff₀ he').mp hak)
  by_contra! hneg
  exact (exp_le_exp.mp hle).not_gt (mul_lt_mul_of_neg_left hneg (neg_lt_zero.mpr h.rate_pos))

end Envelope
end Sharp.Windows.Profile
