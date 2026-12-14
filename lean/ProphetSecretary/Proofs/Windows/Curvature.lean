module

public import ProphetSecretary.Proofs.Windows.Parametric

/-! The two bounds on the derivatives of the inverse integral in win:order.
In terms of the forward integral they read D ≤ y/(1-κE(0)) and D₂ ≤ 2.4 D². -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Profile

lemma affine_square {a b d m : ℝ} (ha : a ≤ b) (hd : 0 < d) (hm : 0 ≤ m) :
    IntervalIntegrable (fun t => 1/(d+m*(t-a))^2) volume a b ∧
    (∫ t in a..b, 1/(d+m*(t-a))^2) = (b-a)/d/(d+m*(b-a)) := by
  have hp (t : ℝ) (ht : t ∈ Icc a b) := add_pos_of_pos_of_nonneg hd
    (mul_nonneg hm (sub_nonneg.mpr ht.1))
  have hc : ContinuousOn (fun t => d+m*(t-a)) (Icc a b) := by fun_prop
  have hi : IntervalIntegrable (fun t => 1/(d+m*(t-a))^2) volume a b :=
    (show ContinuousOn _ (uIcc a b) by
      rw [uIcc_of_le ha]
      exact continuousOn_const.div (hc.pow 2) (fun t ht => pow_ne_zero _ (hp t ht).ne')).intervalIntegrable
  refine ⟨hi, ?_⟩
  let f (t : ℝ) := (t-a)/d/(d+m*(t-a))
  have hc' : ContinuousOn f (Icc a b) :=
    ((continuousOn_id.sub continuousOn_const).div_const d).div hc (fun t ht => (hp t ht).ne')
  have hf (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt f (1/(d+m*(t-a))^2) t := by
    have h := (hp t (Ioo_subset_Icc_self ht)).ne'
    have h' := (hasDerivAt_id' t).sub_const a
    convert (h'.div_const d).div ((h'.const_mul m).const_add d) h using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha hc' hf hi]
  simp [f]

lemma integral_triangle {f : Fn} {y : ℝ} (hy : 0 ≤ y) (hf : ContinuousOn f (Icc 0 y)) :
    IntervalIntegrable (fun t => 2 * f t * ∫ v in t..y, f v) volume 0 y ∧
    (∫ t in (0:ℝ)..y, 2 * f t * ∫ v in t..y, f v) = (∫ t in (0:ℝ)..y, f t)^2 := by
  let g (t : ℝ) := ∫ v in t..y, f v
  have hc : ContinuousOn g (Icc 0 y) := by
    have hi : IntegrableOn f (uIcc 0 y) volume := by rw [uIcc_of_le hy]; exact hf.integrableOn_Icc
    simpa [g,uIcc_of_le hy] using intervalIntegral.continuousOn_primitive_interval_left hi
  have hd (t : ℝ) (ht : t ∈ Ioo 0 y) : HasDerivAt (fun t => - (g t)^2) (2 * f t * g t) t := by
    have hi : IntervalIntegrable f volume t y := (hf.mono (by
      rw [uIcc_of_le ht.2.le]; exact Icc_subset_Icc ht.1.le le_rfl)).intervalIntegrable
    have hh : HasDerivAt g (-f t) t := intervalIntegral.integral_hasDerivAt_left hi
      ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hf.continuousAt (Icc_mem_nhds ht.1 ht.2))
    convert (hh.pow 2).neg using 1
    ring
  have hi : IntervalIntegrable (fun t => 2 * f t * g t) volume 0 y :=
    (((continuousOn_const.mul hf).mul hc).mono (by rw [uIcc_of_le hy])).intervalIntegrable
  refine ⟨hi,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy (hc.pow 2).neg hd hi]
  simp [g]

namespace Envelope
variable {y b k : ℝ} {E : Fn} (h : Envelope y b E)
include h

lemma J_lower (hk : safe E k) : y*k ≤ J y E k := by
  have hh := intervalIntegral.integral_mono_on h.height.1.le (f := fun _ => k)
    intervalIntegrable_const (h.int_J hk) (fun t ht => (le_div_iff₀ (h.den hk ht)).mpr
      (mul_le_of_le_one_right hk.1.le (sub_le_self _ (mul_nonneg hk.1.le (h.nonneg t ht)))))
  simpa [J,intervalIntegral.integral_const] using hh

lemma D_pos (hk : safe E k) : 0 < D y E k := by
  have hh := intervalIntegral.integral_mono_on h.height.1.le (f := fun _ => (1:ℝ))
    intervalIntegrable_const (h.int_D hk) (fun t ht => (le_div_iff₀ (sq_pos_of_pos (h.den hk ht))).mpr
      (by rw [one_mul]; exact pow_le_one₀ (h.den hk ht).le (sub_le_self _ (mul_nonneg hk.1.le (h.nonneg t ht)))))
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hh
  exact h.height.1.trans_le hh

lemma D_upper (hk : safe E k) : D y E k ≤ y/(1-k*E 0) := by
  have hy := h.height.1
  have hd := h.den hk h.zero
  obtain ⟨hint,he⟩ := affine_square hy.le hd
    (div_nonneg (mul_nonneg hk.1.le (h.nonneg 0 h.zero)) hy.le)
  rw [sub_zero, div_mul_cancel₀ _ hy.ne', sub_add_cancel, div_one] at he
  rw [← he]
  apply intervalIntegral.integral_mono_on hy.le (h.int_D hk) hint
  intro t ht
  have hl : 1 - k*E 0 + k*E 0/y*(t-0) ≤ 1 - k*E t := by
    rw [sub_zero, div_mul_eq_mul_div, add_comm, ← le_sub_iff_add_le, div_le_iff₀ hy]
    linarith only [mul_le_mul_of_nonneg_left (h.chord t ht) hk.1.le]
  have hp := add_pos_of_pos_of_nonneg hd
    (mul_nonneg (div_nonneg (mul_nonneg hk.1.le (h.nonneg 0 h.zero)) hy.le)
      (sub_nonneg.mpr ht.1))
  exact one_div_le_one_div_of_le (sq_pos_of_pos hp) (pow_le_pow_left₀ hp.le hl 2)

lemma local_D (hk : safe E k) {t : ℝ} (ht : t ∈ Icc 0 y) :
    E t / (1-k*E t) ≤ 2.4 * ∫ v in t..y, 1/(1-k*E v)^2 := by
  let u := t + E t / 2.4
  have htu : t ≤ u := le_add_of_nonneg_right (div_nonneg (h.nonneg t ht) (by norm_num))
  have huy : u ≤ y := by
    have hs := h.slope t ht y ⟨ht.2,le_rfl⟩
    rw [h.endpoint] at hs
    unfold u
    rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by norm_num : (0 : ℝ) < 2.4)]
    linarith
  have hp := h.den hk ht
  obtain ⟨hi,he⟩ := affine_square htu hp (mul_nonneg hk.1.le (show (0:ℝ) ≤ 2.4 by norm_num))
  have hu : u-t = E t / 2.4 := by unfold u; ring
  have hx : 1-k*E t+k*2.4*(u-t) = 1 := by rw [hu]; ring
  rw [hx, div_one, hu] at he
  have he' : E t / (1-k*E t) =
      2.4 * ∫ v in t..u, 1/(1-k*E t+k*2.4*(v-t))^2 := by rw [he]; ring
  rw [he']
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hc := h.cont_D hk
  have hi' : IntervalIntegrable (fun v => 1/(1-k*E v)^2) volume t y :=
    (hc.mono (by rw [uIcc_of_le ht.2]; exact Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable
  refine le_trans ?_ (intervalIntegral.integral_mono_interval le_rfl htu huy
    (ae_of_all _ fun _ => by dsimp; positivity) hi')
  apply intervalIntegral.integral_mono_on htu hi
    ((hc.mono (by rw [uIcc_of_le htu]; exact Icc_subset_Icc ht.1 huy)).intervalIntegrable)
  intro v hv
  have hv' : v ∈ Icc 0 y := ⟨ht.1.trans hv.1,hv.2.trans huy⟩
  have hle : 1-k*E v ≤ 1-k*E t+k*2.4*(v-t) := by
    linarith only [mul_le_mul_of_nonneg_left (h.slope t ht v ⟨hv.1,hv'.2⟩) hk.1.le]
  exact one_div_le_one_div_of_le (sq_pos_of_pos (h.den hk hv'))
    (pow_le_pow_left₀ (h.den hk hv').le hle 2)

lemma D₂_upper (hk : safe E k) : D₂ y E k ≤ 2.4 * (D y E k)^2 := by
  obtain ⟨hi,he⟩ := integral_triangle h.height.1.le (h.cont_D hk)
  unfold D
  rw [← he, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on h.height.1.le (h.int_D₂ hk) (hi.const_mul _)
  intro t ht
  have hh := mul_le_mul_of_nonneg_left (h.local_D hk ht)
    (show 0 ≤ 2 * (1/(1-k*E t)^2) by positivity)
  convert hh using 1
  · have hp := h.den hk ht
    field_simp
  · ring

end Envelope
end Sharp.Windows.Profile
