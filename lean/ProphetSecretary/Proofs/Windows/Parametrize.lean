module

public import ProphetSecretary.Proofs.Windows.Curvature

/-! A parametric form of the curve π = R_z(v) from win.tex:463–474.
We take v = z-J(k), so that π = k exp(-bv). Retaining negative v on
this curve simplifies the supporting-line proof for the zero extension. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Profile

def value (y : ℝ) (E : Fn) (z k : ℝ) := z-J y E k
def factor (y b : ℝ) (E : Fn) (z k : ℝ) := exp (-b * value y E z k)
def P (y b : ℝ) (E : Fn) (z k : ℝ) := k * factor y b E z k
def speed (y b : ℝ) (E : Fn) (z k : ℝ) :=
  factor y b E z k * (1+k*b*D y E k)

namespace Envelope
variable {y b k z : ℝ} {E : Fn} (h : Envelope y b E)
include h

lemma factor_deriv (hk : safe E k) :
    HasDerivAt (factor y b E z) (factor y b E z k * (b * D y E k)) k := by
  convert (((h.J_deriv hk).const_sub z).const_mul (-b)).exp using 1
  · rfl
  · unfold factor value
    ring

lemma P_deriv (hk : safe E k) : HasDerivAt (P y b E z) (speed y b E z k) k := by
  convert (hasDerivAt_id' k).mul (h.factor_deriv (z := z) hk) using 1
  · rfl
  · unfold speed
    ring

lemma speed_pos (hk : safe E k) : 0 < speed y b E z k := by
  unfold speed factor
  exact mul_pos (exp_pos _) (add_pos zero_lt_one (mul_pos (mul_pos hk.1 h.rate_pos) (h.D_pos hk)))

lemma safe_between {a c : ℝ} (ha : safe E a) (hc : safe E c) {t : ℝ} (ht : t ∈ Icc a c) :
    safe E t := h.safe_mono hc (ha.1.trans_le ht.1) ht.2

lemma P_strict (z : ℝ) : StrictMonoOn (P y b E z) {k | safe E k} := by
  intro a ha c hc hac
  have hs : StrictMonoOn (P y b E z) (Icc a c) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (h.P_deriv (h.safe_between ha hc ht)).continuousAt.continuousWithinAt) ?_
    intro t ht
    have hh := h.safe_between ha hc (interior_subset ht)
    rw [(h.P_deriv hh).deriv]
    exact h.speed_pos hh
  exact hs ⟨le_rfl,hac.le⟩ ⟨hac.le,le_rfl⟩ hac

lemma J_mono : MonotoneOn (J y E) {k | safe E k} := by
  intro a ha c hc hac
  suffices StrictMonoOn (J y E) (Icc a c) from
    this.monotoneOn ⟨le_rfl,hac⟩ ⟨hac,le_rfl⟩ hac
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t ht => (h.J_deriv (h.safe_between ha hc ht)).continuousAt.continuousWithinAt) ?_
  intro t ht
  have hh := h.safe_between ha hc (interior_subset ht)
  rw [(h.J_deriv hh).deriv]
  exact h.D_pos hh

/-- Quantified divergence at the singular endpoint. If k⁻¹=E(0)+c,
the Lipschitz bound gives a logarithmic lower bound tending to infinity. -/
lemma log_bound {c : ℝ} (hc : 0 < c) :
    safe E (1/(E 0 + c)) ∧
    log ((c+2.4*y)/c) / 2.4 ≤ J y E (1/(E 0+c)) := by
  have hp := add_pos_of_nonneg_of_pos (h.nonneg 0 h.zero) hc
  have hk : safe E (1/(E 0+c)) := by
    refine ⟨one_div_pos.mpr hp, ?_⟩
    rw [one_div, inv_mul_eq_div, div_lt_one hp]
    exact lt_add_of_pos_right _ hc
  refine ⟨hk, ?_⟩
  have hd (t : ℝ) (ht : t ∈ Icc 0 y) : 0 < c+2.4*t :=
    add_pos_of_pos_of_nonneg hc (mul_nonneg (by norm_num) ht.1)
  have he : ContinuousOn (fun t => c+2.4*t) (Icc 0 y) := by fun_prop
  have hi : IntervalIntegrable (fun t => 1/(c+2.4*t)) volume 0 y :=
    (show ContinuousOn _ (uIcc 0 y) by
      rw [uIcc_of_le h.height.1.le]
      exact continuousOn_const.div he (fun t ht => (hd t ht).ne')).intervalIntegrable
  have hf (t : ℝ) (ht : t ∈ Ioo 0 y) :
      HasDerivAt (fun t => log (c+2.4*t) / 2.4) (1/(c+2.4*t)) t := by
    have hn := (hd t (Ioo_subset_Icc_self ht)).ne'
    convert ((((hasDerivAt_id' t).const_mul (2.4:ℝ)).const_add c).log hn).div_const 2.4 using 1
    ring
  have hx := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.height.1.le
    ((he.log (fun t ht => (hd t ht).ne')).div_const _) hf hi
  rw [mul_zero, add_zero, ← sub_div, ← log_div (hd y ⟨h.height.1.le,le_rfl⟩).ne' hc.ne'] at hx
  rw [← hx]
  apply intervalIntegral.integral_mono_on h.height.1.le hi (h.int_J hk)
  intro t ht
  have hh := h.slope 0 h.zero t ht
  have hden := h.den hk ht
  rw [div_le_div_iff₀ (hd t ht) hden, one_mul, ← sub_nonneg]
  field_simp
  linarith

lemma large_parameter (hz : z ≤ 1) :
    ∃ k, safe E k ∧ 1 ≤ P y b E z k := by
  let c := 2.4*y / exp 24
  have hy := h.height
  have hc : 0 < c := div_pos (mul_pos (by norm_num) hy.1) (exp_pos _)
  have he : c * exp 24 = 2.4*y := div_mul_cancel₀ _ (exp_pos _).ne'
  obtain ⟨hk,hJ⟩ := h.log_bound hc
  refine ⟨_,hk,?_⟩
  have hle : exp 24 ≤ (c+2.4*y)/c :=
    (le_div_iff₀ hc).mpr (by rw [mul_comm,he]; linarith)
  have hl := log_le_log (exp_pos _) hle
  rw [log_exp] at hl
  have h10 : 10 ≤ J y E (1/(E 0+c)) := by
    exact le_trans ((le_div_iff₀ (by norm_num : (0:ℝ) < 2.4)).mpr (by linarith)) hJ
  have hb : 0.7 ≤ b := by linarith [h.rate_lower]
  have hv : 9 ≤ -value y E z (1/(E 0+c)) := by unfold value; linarith
  have hE := h.top
  have hcp : c ≤ 2.4 := by
    unfold c
    rw [div_le_iff₀ (exp_pos _)]
    linarith [hy.2,add_one_le_exp 24]
  unfold P factor
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (add_pos_of_nonneg_of_pos (h.nonneg 0 h.zero) hc)]
  apply le_trans _ (add_one_le_exp _)
  rw [one_div] at hv
  linarith only [hE,hcp,mul_le_mul hb hv (by norm_num) h.rate_pos.le]

lemma parameter {p : ℝ} (hz : 0 < z) (hzp : z ≤ p) (hp : p ≤ 1) :
    ∃ k, safe E k ∧ P y b E z k = p := by
  let a := z/2
  have ha : 0 < a := half_pos hz
  have ha' : a ≤ 1/2 := div_le_div_of_nonneg_right (hzp.trans hp) (by norm_num)
  have hk : safe E a := ⟨ha, (mul_le_of_le_one_right ha.le h.top).trans_lt (by linarith)⟩
  have hJ : J y E a ≤ z := by
    have hh := intervalIntegral.integral_mono_on h.height.1.le (h.int_J hk)
      (g := fun _ => z) intervalIntegrable_const (fun t ht => (div_le_iff₀ (h.den hk ht)).mpr
        (by
          have hE := (mul_le_of_le_one_right ha.le ((h.anti h.zero ht ht.1).trans h.top)).trans ha'
          unfold a at *
          nlinarith [mul_le_mul_of_nonneg_left hE hz.le]))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hh
    exact hh.trans (mul_le_of_le_one_left hz.le h.height.2.le)
  have hpa : P y b E z a ≤ p :=
    (mul_le_of_le_one_right ha.le (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.rate_pos.le)
        (sub_nonneg.mpr hJ)))).trans ((half_le_self hz.le).trans hzp)
  obtain ⟨c,hc,hpc⟩ := h.large_parameter (hzp.trans hp)
  have hac := ((h.P_strict z).le_iff_le hk hc).mp (hpa.trans (hp.trans hpc))
  have hcont : ContinuousOn (P y b E z) (Icc a c) :=
    fun _ ht => (h.P_deriv (h.safe_between hk hc ht)).continuousAt.continuousWithinAt
  obtain ⟨k,ht,he⟩ := intermediate_value_Icc hac hcont
    (show p ∈ Icc (P y b E z a) (P y b E z c) from ⟨hpa,hp.trans hpc⟩)
  exact ⟨k,h.safe_between hk hc ht,he⟩

end Envelope
end Sharp.Windows.Profile
