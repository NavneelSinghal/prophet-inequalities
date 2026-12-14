module

public import ProphetSecretary.Proofs.FO.SmallDual

/-! The individual terms Ξᵢ in free-order.tex:699–760. Substitution with respect
to the atomless measure dηᵢ implements the inverse rᵢ(u) without any assumption
of strict increase. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology

namespace Sharp.FO.Small
open Arrival
variable {n : ℕ} {a : Fin n → ℝ} {X : Family n} {g c : ℝ}

def η (X : Family n) (g : ℝ) (a : Fin n → ℝ) (i : Fin n) (r : ℝ) :=
  1 - survival X g a i r

def corr (X : Family n) (g : ℝ) (a : Fin n → ℝ) (i : Fin n) (c r : ℝ) :=
  density X g a i r * (a i*r * cap X a c (η X g a i r / c))

lemma corr_int (hX : Regular X) (ha : Speeds a) (hg : g ∈ Ioo (0:ℝ) 1) (i : Fin n)
    (hc : c ∈ Ioo (0:ℝ) 1) : Integrable (corr X g a i c) (dropLaw X a i) := by
  have hm : Measurable (η X g a i) :=
    measurable_const.sub (Choice.hazard_monotone (upper hX) hX hg ha i).measurable.neg.exp
  have hm' : Measurable (corr X g a i c) :=
    (density_meas hX hg ha i).mul ((measurable_const.mul measurable_id).mul
      ((cap_meas hX ha c).comp (hm.div_const c)))
  have hi : Integrable (density X g a i) (dropLaw X a i) :=
    Choice.load_integrable (upper hX) hX hg ha i
  apply hi.mono' hm'.aestronglyMeasurable
  filter_upwards [density_nn hX hg ha i, Arrival.speed_bound hX ha i] with r hr hs
  have ht := cap_mem hX ha (show c ∈ Ico (0:ℝ) 1 from ⟨hc.1.le,hc.2⟩) (η X g a i r / c)
  have hn := mul_nonneg hs.1 ht.1
  unfold corr
  rw [Real.norm_of_nonneg (mul_nonneg hr hn)]
  exact mul_le_of_le_one_right hr ((mul_le_of_le_one_right hs.1 ht.2).trans hs.2)

lemma corr_bound (hX : Regular X) (ha : Speeds a) (hg : g ∈ Ioo (0:ℝ) 1) (i : Fin n)
    (hc : c ∈ Ioo (0:ℝ) 1) :
    (∫ r, corr X g a i c r ∂dropLaw X a i) ≤ c*B X a c := by
  have := dG_finite hX hg ha i
  have := drop_noAtoms hX ha i
  have : NullSingletonClass (dG X g a i) := weighted_noAtoms _ _
  let μ := weighted (dG X g a i) (fun u => a i*u)
  have hm : Measurable (fun u : ℝ => a i*u) := measurable_const.mul measurable_id
  have hs : ∀ᵐ u ∂dG X g a i, a i*u ∈ Icc 0 1 :=
    (withDensity_absolutelyContinuous _ _).ae_le (Arrival.speed_bound hX ha i)
  have hn : 0 ≤ᵐ[dG X g a i] (fun u => a i*u) := hs.mono fun _ h => h.1
  have hi : Integrable (fun u => a i*u) (dG X g a i) := by
    refine (integrable_const 1).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hs] with r hr
    rw [Real.norm_of_nonneg hr.1]
    exact hr.2
  have : IsFiniteMeasure μ := weighted_finite hi hn
  have : NullSingletonClass μ := weighted_noAtoms _ _
  have hev : ∀ᵐ r ∂μ, r ∈ Icc 0 (1/a i) :=
    (withDensity_absolutelyContinuous _ _).ae_le (dG_support hX ha g i)
  have he (r : ℝ) (hr : 0 ≤ r) : cum μ r = η X g a i r :=
    (weighted_cum hi hn r).trans (survival_single hX hg ha i hr)
  calc
    _ = ∫ r, cap X a c (η X g a i r / c) ∂μ := by
      rw [show μ = weighted (dG X g a i) (fun u => a i*u) from rfl, weighted_integral hm hn,
        dG, weighted_integral (density_meas hX hg ha i) (density_nn hX hg ha i)]
      rfl
    _ = ∫ r, cap X a c (cum μ r / c) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hev] with r hr
      rw [he r hr.1]
    _ = ∫ u in (0:ℝ)..cum μ (1/a i), cap X a c (u/c) := by
      have hh := integral_cum μ (one_div_nonneg.mpr (ha.1 i).le)
        (f := fun u => cap X a c (u/c)) ((cap_meas hX ha c).comp (measurable_id.div_const c))
      rw [Measure.restrict_eq_self_of_ae_mem hev] at hh
      exact hh
    _ ≤ _ := by
      rw [intervalIntegral.integral_comp_div _ hc.1.ne', zero_div, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (cap_bound hX ha ⟨hc.1.le,hc.2⟩
        (div_nonneg measureReal_nonneg hc.1.le)) hc.1.le

lemma point (hX : Regular X) (ha : Speeds a) (hg : g ∈ Ioo (0:ℝ) 1) (i : Fin n)
    (hc : c ∈ Ioo (0:ℝ) 1) {r : ℝ} (hr : 0 < r) :
    a i*kernelP g (T X a r)*(c*T X a r - η X g a i r) ≤ c*corr X g a i c r := by
  let u := η X g a i r / c
  have hη : η X g a i r = c*u := (mul_div_cancel₀ _ hc.1.ne').symm
  have hS : 1 - c*u = survival X g a i r := by rw [← hη,η,sub_sub_cancel]
  have hSp : 0 < survival X g a i r := exp_pos _
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr
    (exp_le_one_iff.mpr (neg_nonpos.mpr (Choice.hazard_nonneg (upper hX) hg ha i r)))) hc.1.le
  have hk := (Choice.kernel_mem hg (T_le_one hX ha hr.le)).1
  change _ ≤ c*(density X g a i r * (a i*r * cap X a c u))
  rw [hη,density]
  rcases le_total u 1 with h | h
  · have hh := (div_le_iff₀ hr).mp (W_trial hX ha ⟨hu,h⟩ hr)
    rw [cap_at ⟨hu,h⟩, hS]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hh
      (mul_nonneg (mul_nonneg (ha.1 i).le hk) hc.1.le)]
  · have ht := (T_le_one hX ha hr.le).trans h
    exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (ha.1 i).le hk)
      (sub_nonpos.mpr (mul_le_mul_of_nonneg_left ht hc.1.le))).trans
      (mul_nonneg hc.1.le (mul_nonneg (mul_nonneg hk hSp.le)
        (mul_nonneg (mul_nonneg (ha.1 i).le hr.le) (cap_mem hX ha ⟨hc.1.le,hc.2⟩ u).1)))

def Ui (X : Family n) (g : ℝ) (a : Fin n → ℝ) (i : Fin n) :=
  a i * ∫ r, kernelP g (T X a r) ∂dropLaw X a i

def U (X : Family n) (g : ℝ) (a : Fin n → ℝ) := ∑ i, Ui X g a i

lemma kernel_int (hX : Regular X) (ha : Speeds a) (hg : g ∈ Ioo (0:ℝ) 1) (i : Fin n) :
    Integrable (fun r => kernelP g (T X a r)) (dropLaw X a i) := by
  have := drop_prob hX ha i
  apply (integrable_const (kernelP g 1)).mono' (Choice.kernel_meas hX g a).aestronglyMeasurable
  filter_upwards [drop_support hX ha i] with r hr
  have hp := Choice.kernel_mem hg (T_le_one hX ha hr.1)
  rw [Real.norm_of_nonneg hp.1]
  exact hp.2

lemma tilt (hX : Regular X) (ha : Speeds a) (hg : g ∈ Ioo (0:ℝ) 1) (i : Fin n)
    (hc : c ∈ Ioo (0:ℝ) 1) {b : ℝ} (hb : c = g*b) :
    a i*load X g a i - (1-b)*Ui X g a i - c*a i ≤ c^2*B X a c := by
  have := drop_prob hX ha i
  have := drop_noAtoms hX ha i
  have hi : Integrable (density X g a i) (dropLaw X a i) :=
    Choice.load_integrable (upper hX) hX hg ha i
  have hci : Integrable (fun _ => c*a i) (dropLaw X a i) := integrable_const _
  have hki := ((kernel_int hX ha hg i).const_mul (a i)).const_mul (1-b)
  have he : c*a i = ∫ _, c*a i ∂dropLaw X a i := by simp
  change a i * (∫ r, density X g a i r ∂dropLaw X a i) - _ - _ ≤ _
  erw [Ui, he, ← integral_const_mul, ← integral_const_mul (a i) (fun r => kernelP g (T X a r)),
    ← integral_const_mul, ← integral_sub (hi.const_mul (a i)) hki,
    ← integral_sub ((hi.const_mul (a i)).sub hki) hci, sq, mul_assoc c c]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (corr_bound hX ha hg i hc) hc.1.le)
  rw [← integral_const_mul]
  apply integral_mono_ae (((hi.const_mul (a i)).sub hki).sub hci)
    ((corr_int hX ha hg i hc).const_mul c)
  filter_upwards [drop_support hX ha i, show ∀ᵐ r ∂dropLaw X a i, r ≠ 0 from ae_iff.mpr (by simp)] with r hr hne
  refine le_trans (le_of_eq ?_) (point hX ha hg i hc (hr.1.lt_of_ne hne.symm))
  have hk : kernelP g (T X a r)*(1-g*T X a r) = g :=
    div_mul_cancel₀ _ (Choice.kernel_den_pos hg (T_le_one hX ha hr.1)).ne'
  simp only [Pi.sub_apply,η,density,hb]
  linarith only [congrArg (fun x => a i*b*x) hk]

end Sharp.FO.Small
