module

public import ProphetSecretary.Proofs.FO.ArrivalDrops

/-! Bounds and measurability for the two integrals in Lemma fp. -/

@[expose] public section
noncomputable section

namespace Sharp.FO.Choice
open MeasureTheory Set Real Arrival
variable {n : ℕ} {X : Family n} {a : Fin n → ℝ} {g : ℝ}

theorem C_cont (hX : Regular X) (i : Fin n) : Continuous (Cᵢ X i) :=
  intervalIntegral.continuous_primitive (fun _ _ => (pi_cont hX i).intervalIntegrable ..) _

/-- Continuity of T with speed and time varying together. -/
theorem T_comp {α : Type} [TopologicalSpace α] {s : Set α} {v : α → Fin n → ℝ}
    {r : α → ℝ} (hX : Regular X) (hv : ∀ i, ContinuousOn (fun x => v x i) s)
    (hr : ContinuousOn r s) : ContinuousOn (fun x => T X (v x) (r x)) s := by
  apply continuousOn_finsetSum
  intro i _
  have h := (hv i).mul hr
  exact ((C_cont hX i).comp_continuousOn h).sub (h.mul ((pi_cont hX i).comp_continuousOn h))

theorem T_cont (hX : Regular X) (a : Fin n → ℝ) : Continuous (T X a) :=
  continuousOn_univ.mp (T_comp (v := fun _ => a) hX (fun _ => continuousOn_const) continuousOn_id)

theorem kernel_meas (hX : Regular X) (g : ℝ) (a : Fin n → ℝ) :
    Measurable (fun r => kernelP g (T X a r)) :=
  measurable_const.div (measurable_const.sub (measurable_const.mul (T_cont hX a).measurable))

theorem kernel_den_pos (hg : g ∈ Ioo 0 1) {t : ℝ} (ht : t ≤ 1) : 0 < 1 - g*t :=
  sub_pos.mpr ((mul_le_of_le_one_right hg.1.le ht).trans_lt hg.2)

theorem kernel_mem (hg : g ∈ Ioo 0 1) {t : ℝ} (ht : t ≤ 1) :
    kernelP g t ∈ Icc 0 (kernelP g 1) :=
  ⟨(div_pos hg.1 (kernel_den_pos hg ht)).le,
   div_le_div_of_nonneg_left hg.1.le (kernel_den_pos hg le_rfl)
    (sub_le_sub_left (mul_le_mul_of_nonneg_left ht hg.1.le) _)⟩

theorem hazard_meas (hX : Regular X) (g : ℝ) (a : Fin n → ℝ) (i : Fin n) :
    Measurable (fun r => kernelP g (T X a r) * (a i * r)) :=
  (kernel_meas hX g a).mul (measurable_const.mul measurable_id)

variable (hT : ∀ a, Speeds a → ∀ r, 0 ≤ r → T X a r ≤ 1)
include hT

theorem hazard_integrand (hg : g ∈ Ioo 0 1) (ha : Speeds a) (i : Fin n)
    {r : ℝ} (hr : r ∈ Icc 0 (1 / a i)) :
    kernelP g (T X a r) * (a i * r) ∈ Icc 0 (kernelP g 1) := by
  have hm := kernel_mem hg (hT a ha _ hr.1)
  have he : a i * r ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ (ha.1 i)).mp hr.2
  exact ⟨mul_nonneg hm.1 (mul_nonneg (ha.1 i).le hr.1),
    (mul_le_of_le_one_right hm.1 he).trans hm.2⟩

theorem hazard_integrable (hX : Regular X) (hg : g ∈ Ioo 0 1) (ha : Speeds a) (i : Fin n) :
    Integrable (fun r => kernelP g (T X a r) * (a i * r)) (dropLaw X a i) := by
  have := drop_prob hX ha i
  apply (integrable_const (kernelP g 1)).mono' (hazard_meas hX g a i).aestronglyMeasurable
  filter_upwards [drop_support hX ha i] with r hr
  have hm := hazard_integrand hT hg ha i hr
  simpa only [Real.norm_eq_abs, abs_of_nonneg hm.1] using hm.2

theorem hazard_nonneg (hg : g ∈ Ioo 0 1) (ha : Speeds a) (i : Fin n) (r : ℝ) :
    0 ≤ hazard X g a i r := by
  apply setIntegral_nonneg measurableSet_Icc
  exact fun u hu => mul_nonneg (kernel_mem hg (hT a ha u hu.1)).1 (mul_nonneg (ha.1 i).le hu.1)

theorem hazard_monotone (hX : Regular X) (hg : g ∈ Ioo 0 1) (ha : Speeds a) (i : Fin n) :
    Monotone (hazard X g a i) := by
  intro u v huv
  apply setIntegral_mono_set (hazard_integrable hT hX hg ha i).integrableOn
  · apply ae_restrict_of_ae
    filter_upwards [drop_support hX ha i] with r hr using (hazard_integrand hT hg ha i hr).1
  · exact Filter.Eventually.of_forall (fun _ hr => Icc_subset_Icc_right huv hr)

theorem load_meas (hX : Regular X) (hg : g ∈ Ioo 0 1) (ha : Speeds a) (i : Fin n) :
    Measurable (fun r => kernelP g (T X a r) * exp (-hazard X g a i r)) :=
  (kernel_meas hX g a).mul (hazard_monotone hT hX hg ha i).measurable.neg.exp

theorem load_integrand (hg : g ∈ Ioo 0 1) (ha : Speeds a) (i : Fin n)
    {r : ℝ} (hr : 0 ≤ r) :
    kernelP g (T X a r) * exp (-hazard X g a i r) ∈ Icc 0 (kernelP g 1) := by
  have hm := kernel_mem hg (hT a ha _ hr)
  have he := exp_le_one_iff.mpr (neg_nonpos.mpr (hazard_nonneg hT hg ha i r))
  exact ⟨mul_nonneg hm.1 (exp_pos _).le, (mul_le_of_le_one_right hm.1 he).trans hm.2⟩

theorem load_integrable (hX : Regular X) (hg : g ∈ Ioo 0 1) (ha : Speeds a) (i : Fin n) :
    Integrable (fun r => kernelP g (T X a r) * exp (-hazard X g a i r)) (dropLaw X a i) := by
  have := drop_prob hX ha i
  apply (integrable_const (kernelP g 1)).mono' (load_meas hT hX hg ha i).aestronglyMeasurable
  filter_upwards [drop_support hX ha i] with r hr
  have hm := load_integrand hT hg ha i hr.1
  simpa only [Real.norm_eq_abs, abs_of_nonneg hm.1] using hm.2

theorem load_mem (hX : Regular X) (hg : g ∈ Ioo 0 1) (ha : Speeds a) (i : Fin n) :
    load X g a i ∈ Icc 0 (kernelP g 1) := by
  have := drop_prob hX ha i
  constructor
  · exact integral_nonneg_of_ae ((drop_support hX ha i).mono fun _ hr =>
      (load_integrand hT hg ha i hr.1).1)
  · calc
      _ ≤ ∫ _r, kernelP g 1 ∂dropLaw X a i :=
        integral_mono_ae (load_integrable hT hX hg ha i) (integrable_const _)
          ((drop_support hX ha i).mono fun _ hr => (load_integrand hT hg ha i hr.1).2)
      _ = _ := by simp

end Sharp.FO.Choice
