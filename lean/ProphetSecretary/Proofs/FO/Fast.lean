module

public import ProphetSecretary.Proofs.FO.ArrivalMonotone
public import ProphetSecretary.Proofs.FO.PrefixGrid

/-! The largest speed case and the final increase of g (free-order.tex:552–578, 653–661). -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology

namespace Sharp.FO.Finish
open Arrival
variable {n : ℕ} {a : Fin n → ℝ} {X : Family n} {g b r : ℝ}

lemma kernel_increase (hg : g ∈ Ioo (0:ℝ) 1) (h : g ≤ b) (hb : b ≤ 3/4)
    {t : ℝ} (ht : t ≤ 1) : kernelP b t ≤ kernelP g t + 16*(b-g) := by
  have hd : 1/4 ≤ 1-b*t := by linarith [mul_le_of_le_one_right (hg.1.le.trans h) ht]
  have hd' : 1/4 ≤ 1-g*t := by linarith [mul_le_of_le_one_right hg.1.le ht]
  have hp := mul_le_mul hd hd' (by norm_num) (by linarith)
  rw [← sub_le_iff_le_add', kernelP, kernelP,
    div_sub_div _ _ (by linarith) (by linarith),
    div_le_iff₀ (by linarith)]
  linarith [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr h)]

lemma load_increase (hX : Regular X) (ha : Speeds a) (hg : g ∈ Ioo (0:ℝ) 1)
    (h : g ≤ b) (hb : b ≤ 3/4) (i : Fin n) :
    load X b a i ≤ load X g a i + 16*(b-g) := by
  have hb' : b ∈ Ioo (0:ℝ) 1 := ⟨hg.1.trans_le h,by linarith⟩
  have := drop_prob hX ha i
  have hc : Integrable (fun _ => 16*(b-g)) (dropLaw X a i) := integrable_const _
  have he : (∫ _ in univ, 16*(b-g) ∂dropLaw X a i) = 16*(b-g) := by simp
  rw [load, load, ← he, setIntegral_univ,
    ← integral_add (Choice.load_integrable (upper hX) hX hg ha i) hc]
  apply integral_mono_ae (Choice.load_integrable (upper hX) hX hb' ha i)
    ((Choice.load_integrable (upper hX) hX hg ha i).add hc)
  filter_upwards [drop_support hX ha i] with r hr
  have ht := T_le_one hX ha hr.1
  have hs := exp_le_exp.mpr (neg_le_neg (Big.hazard_mono_target hX ha hg hb' h i r))
  have hs' := exp_le_one_iff.mpr (neg_nonpos.mpr (Choice.hazard_nonneg (upper hX) hg ha i r))
  apply le_trans (mul_le_mul_of_nonneg_left hs (Choice.kernel_mem hb' ht).1)
  apply le_trans (mul_le_mul_of_nonneg_right (kernel_increase hg h hb ht) (exp_pos _).le)
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right (by linarith) hs')

lemma term_cum (hX : Regular X) (ha : Speeds a) (i : Fin n) (hr : 0 ≤ r) :
    cum (dTi X a i) r = Cᵢ X i (a i*r) - a i*r*πwin X i (a i*r) :=
  (weighted_cum (speed_int hX ha i) (speed_nn hX ha i) r).trans (T_term hX ha i hr)

lemma term_le (hX : Regular X) (ha : Speeds a) (i : Fin n) (hr : 0 ≤ r) :
    cum (dTi X a i) r ≤ T X a r := by
  have := dT_finite hX ha
  rw [← cum_T hX ha hr]
  exact ENNReal.toReal_mono (measure_ne_top (dT X a) _) (Measure.le_sum (dTi X a) i _)

lemma survival_le (hX : Regular X) (ha : Speeds a) (hg : g ∈ Ioo (0:ℝ) 1)
    (i : Fin n) (hr : 0 ≤ r) :
    survival X g a i r ≤ 1-g*cum (dTi X a i) r := by
  let μ := dTi X a i
  have : IsFiniteMeasure μ := dTi_finite hX ha i
  have : NullSingletonClass μ := by
    have := drop_noAtoms hX ha i
    exact weighted_noAtoms _ _
  have tm {x : ℝ} (hx : 0 ≤ x) : cum μ x ∈ Icc 0 1 :=
    ⟨measureReal_nonneg, (term_le hX ha i hx).trans (T_le_one hX ha hx)⟩
  rw [survival, ← Real.le_log_iff_exp_le (Choice.kernel_den_pos hg (tm hr).2),
    neg_le, ← integral_kernel hg (tm hr)]
  have hm : Measurable (kernelP g) :=
    measurable_const.div (measurable_const.sub (measurable_const.mul measurable_id))
  have hi : ContinuousOn (fun u => kernelP g (cum μ u)) (Icc 0 r) :=
    (Loss.kernel_cont hg).comp (cum_cont μ).continuousOn (fun _ h => tm h.1)
  have hj : ContinuousOn (fun u => kernelP g (T X a u)) (Icc 0 r) :=
    (Loss.kernel_cont hg).comp (Choice.T_cont hX a).continuousOn
      (fun _ h => T_mem hX ha h.1)
  rw [← integral_cum μ hr hm]
  apply le_trans (b := ∫ u in Icc 0 r, kernelP g (T X a u) ∂μ)
  · apply setIntegral_mono_on hi.integrableOn_Icc hj.integrableOn_Icc measurableSet_Icc
    intro u hu
    exact div_le_div_of_nonneg_left hg.1.le (Choice.kernel_den_pos hg (T_le_one hX ha hu.1))
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (term_le hX ha i hu.1) hg.1.le) _)
  · unfold μ dTi
    rw [weighted_setIntegral (w := fun u => a i*u) (measurable_const.mul measurable_id)
      (speed_nn hX ha i) _ _ measurableSet_Icc]
    exact le_of_eq (integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _))

lemma others_bound (hX : Regular X) (ha : Speeds a) (i : Fin n) (hr : 0 ≤ r) :
    T X a r - cum (dTi X a i) r ≤ (1-a i)*r := by
  have hl (j : Fin n) : Cᵢ X j (a j*r) - a j*r*πwin X j (a j*r) ≤ a j*r := by
    have hp := mul_nonneg (ha.1 j).le hr
    apply le_trans (sub_le_self _ (mul_nonneg hp (pi_mem hX j _).1))
    apply le_trans (intervalIntegral.integral_mono_on hp
      ((pi_cont hX j).intervalIntegrable _ _) intervalIntegrable_const
      (fun p _ => (pi_mem hX j p).2))
    simp
  rw [T, term_cum hX ha i hr, ← Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  apply le_trans (Finset.sum_le_sum (s := Finset.univ.erase i) (fun j _ => hl j))
  rw [← Finset.sum_mul, Finset.sum_erase_eq_sub (Finset.mem_univ _), ha.2]

lemma T_cutoff (hX : Regular X) (ha : Speeds a) (i : Fin n) (hr : 0 ≤ r) :
    T X a r ≤ 1 - a i*r*πwin X i (a i*r) := by
  have hp (j : Fin n) := mul_nonneg (ha.1 j).le hr
  rw [T, Finset.sum_sub_distrib]
  exact sub_le_sub ((border hX (fun j => a j*r) hp).trans
    (sub_le_self _ (Finset.prod_nonneg (fun _ _ => le_max_right _ _))))
    (Finset.single_le_sum (f := fun j => a j*r*πwin X j (a j*r))
      (fun j _ => mul_nonneg (hp j) (pi_mem hX j _).1) (Finset.mem_univ _))

lemma speed_le (ha : Speeds a) (i : Fin n) : a i ≤ 1 :=
  (Finset.single_le_sum (f := a) (fun j _ => (ha.1 j).le)
    (Finset.mem_univ i)).trans ha.2.le

lemma density_excess (hX : Regular X) (ha : Speeds a) (hg : g ∈ Ioo (0:ℝ) 1)
    (i : Fin n) (hr : 0 ≤ r) (hp : a i*r ≤ 1) :
    density X g a i r ≤ g + g*((1-a i)/a i)*kernelP g (dropF X a i r) := by
  have ht := Choice.kernel_den_pos hg (T_le_one hX ha hr)
  have hb : dropF X a i r ≤ 1 := sub_le_self _ (pi_mem hX i _).1
  have hd := Choice.kernel_den_pos hg hb
  have hf : a i*r * (1-g*dropF X a i r) ≤ 1-g*T X a r := by
    unfold dropF
    linarith [mul_le_mul_of_nonneg_left (T_cutoff hX ha i hr) hg.1.le,
      mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hg.2.le)]
  have hs := mul_le_mul_of_nonneg_left (survival_le hX ha hg i hr)
    (Choice.kernel_mem hg (T_le_one hX ha hr)).1
  apply le_trans hs
  have hp' := ha.1 i
  have hc : 0 ≤ g^2*((1-a i)/a i) :=
    mul_nonneg (sq_nonneg _) (div_nonneg (sub_nonneg.mpr (speed_le ha i)) hp'.le)
  have h := mul_le_mul_of_nonneg_left hf hc
  have h' := mul_le_mul_of_nonneg_left (others_bound hX ha i hr) (sq_nonneg g)
  calc
    _ ≤ g + (g^2*((1-a i)/a i))*(a i*r)/(1-g*T X a r) := by
      unfold kernelP
      field_simp
      linarith [mul_le_mul_of_nonneg_right h' hp'.le]
    _ ≤ _ := by
      apply add_le_add le_rfl
      rw [kernelP, ← mul_div_assoc _ g, div_le_div_iff₀ ht hd]
      linarith

lemma drop_cum (hX : Regular X) (ha : Speeds a) (i : Fin n) (r : ℝ) :
    cum (dropLaw X a i) r = dropF X a i r := by
  have he : Icc (0:ℝ) r =ᵐ[dropLaw X a i] Iic r := by
    filter_upwards [drop_support hX ha i] with u hu
    exact ⟨fun h => h.2, fun h => ⟨hu.1, h⟩⟩
  rw [cum, measureReal_congr he, drop_cdf hX ha]
  rfl

lemma load_fast (hX : Regular X) (ha : Speeds a) (hg : g ∈ Ioo (0:ℝ) 1) (i : Fin n) :
    load X g a i ≤ g + g*((1-a i)/a i)*(-log (1-g)) := by
  have := drop_prob hX ha i
  have := drop_noAtoms hX ha i
  have hm : Measurable (kernelP g) :=
    measurable_const.div (measurable_const.sub (measurable_const.mul measurable_id))
  have hid : (∫ r, kernelP g (dropF X a i r) ∂dropLaw X a i) = -log (1-g) := by
    have hh := integral_cum (dropLaw X a i) (one_div_nonneg.mpr (ha.1 i).le) hm
    simp only [Measure.restrict_eq_self_of_ae_mem (drop_support hX ha i),
      drop_cum hX ha, dropF_end X ha, integral_kernel hg (right_mem_Icc.mpr zero_le_one),
      mul_one] at hh
    exact hh
  have hi : Integrable (fun r => kernelP g (dropF X a i r)) (dropLaw X a i) := by
    refine (integrable_const (kernelP g 1)).mono'
      (hm.comp (dropF_cont hX a i).measurable).aestronglyMeasurable ?_
    filter_upwards with r
    have h := Choice.kernel_mem hg (show dropF X a i r ≤ 1 from
      sub_le_self _ (pi_mem hX i _).1)
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  have hi' := hi.const_mul (g*((1-a i)/a i))
  have hc : Integrable (fun _ => g) (dropLaw X a i) := integrable_const _
  apply le_trans (integral_mono_ae (Choice.load_integrable (upper hX) hX hg ha i)
    (hc.add hi') ?_)
  · simp only [Pi.add_apply, integral_add hc hi', integral_const_mul, hid]
    simp
  · filter_upwards [drop_support hX ha i, Arrival.speed_bound hX ha i] with r hr hp
    exact density_excess hX ha hg i hr.1 hp.2

lemma log_bound (hg : g < 0.7456) : -log (1-g) ≤ 1.37 := by
  rw [← log_inv, log_le_iff_le_exp (inv_pos.mpr (by linarith : 0 < 1-g))]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.37) 11
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  apply le_trans (b := ((1:ℝ)-0.7456)⁻¹)
  · exact (inv_le_inv₀ (by linarith) (by norm_num)).mpr (by linarith)
  · linarith

lemma fastest (hX : Regular X) (ha : Speeds a) (hg : g ∈ Ioo (0:ℝ) 0.7456)
    (i : Fin n) (hd : 0.802 ≤ a i) : load X g a i < 0.998 := by
  have h := load_fast hX ha (g := g) ⟨hg.1, by linarith [hg.2]⟩ i
  have hw : (1-a i)/a i ≤ 0.198/0.802 := (div_le_iff₀ (ha.1 i)).mpr (by linarith)
  have hn := div_nonneg (sub_nonneg.mpr (speed_le ha i)) (ha.1 i).le
  have hu := mul_le_mul_of_nonneg_left (log_bound hg.2) (mul_nonneg hg.1.le hn)
  have hv := mul_le_mul_of_nonneg_left hw hg.1.le
  linarith [hg.2]

end Sharp.FO.Finish
