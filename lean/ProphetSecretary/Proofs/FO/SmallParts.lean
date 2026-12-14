module

public import ProphetSecretary.Proofs.FO.SmallSlope

/-! Stieltjes integration by parts for the aggregate and the limiting curve
(free-order.tex:826–838). Writing the increments of P as integrals of P²
and changing the integration order gives the boundary term g and the tail
integral directly, including any intervals where T is constant. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology

namespace Sharp.FO.Small
open Arrival
variable {n : ℕ} {a : Fin n → ℝ} {X : Family n} {g : ℝ}

lemma int_parts (hg : g ∈ Ioo (0:ℝ) 1) (μ : Law) [IsProbabilityMeasure μ]
    {F : ℝ → ℝ} (hm : Measurable F) (hr : ∀ᵐ r ∂μ, F r ∈ Icc 0 1) :
    (∫ r, kernelP g (F r) ∂μ) - g =
      ∫ t in Ioo (0:ℝ) 1, (kernelP g t)^2*tail μ F t := by
  let f := fun r t : ℝ => if t < F r then (kernelP g t)^2 else 0
  have hi : IntegrableOn (fun t => (kernelP g t)^2) (Ioo (0:ℝ) 1) :=
    ((Loss.kernel_cont hg).pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hf : Integrable (Function.uncurry f) (μ.prod (volume.restrict (Ioo 0 1))) :=
    (hi.comp_snd μ).indicator (measurableSet_lt measurable_snd (hm.comp measurable_fst))
  have hk : Integrable (fun r => kernelP g (F r)) μ := by
    refine (integrable_const (kernelP g 1)).mono' (measurable_const.div (measurable_const.sub (measurable_const.mul hm))).aestronglyMeasurable ?_
    filter_upwards [hr] with r h
    have hh := Choice.kernel_mem hg h.2
    rw [Real.norm_of_nonneg hh.1]
    exact hh.2
  calc
    _ = ∫ r, kernelP g (F r) - g ∂μ := by rw [integral_sub hk (integrable_const _)]; simp
    _ = ∫ r, ∫ t in Ioo (0:ℝ) 1, f r t ∂volume ∂μ := by
      apply integral_congr_ae
      filter_upwards [hr] with r h
      change _ = ∫ t in Ioo (0:ℝ) 1, (Iio (F r)).indicator (fun t => (kernelP g t)^2) t
      have he : Ioo (0:ℝ) 1 ∩ Iio (F r) = Ioo 0 (F r) :=
        Set.ext fun t => ⟨fun h => ⟨h.1.1,h.2⟩,fun ht => ⟨⟨ht.1,ht.2.trans_le h.2⟩,ht.2⟩⟩
      rw [setIntegral_indicator measurableSet_Iio, he,Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le h.1, Loss.kernel_primitive hg h.1 le_rfl h.2]
      simp [kernelP]
    _ = _ := by
      rw [integral_integral_swap hf]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t _
      change (∫ r, {u | t < F u}.indicator (fun _ => (kernelP g t)^2) r ∂μ) = _
      rw [integral_indicator_const _ (measurableSet_lt measurable_const hm),smul_eq_mul,mul_comm]
      rfl

def expo := weighted (volume.restrict (Ioi (0:ℝ))) (fun r => exp (-r))

lemma expo_eval (s : Set ℝ) (hs : MeasurableSet s) :
    expo.real s = ∫ x in Ioi (0:ℝ) ∩ s, exp (-x) := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] (fun r => exp (-r)) :=
    Eventually.of_forall fun _ => (exp_pos _).le
  have hi : IntegrableOn (fun r => exp (-r)) s (volume.restrict (Ioi (0:ℝ))) :=
    (integrableOn_exp_neg_Ioi 0).integrable.integrableOn
  rw [expo, Measure.real,weighted,withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_restrict_of_ae hn),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae hn)),
    Measure.restrict_restrict hs, inter_comm]

lemma expo_prob : IsProbabilityMeasure expo := by
  have : IsFiniteMeasure expo :=
    weighted_finite (integrableOn_exp_neg_Ioi 0) (Eventually.of_forall fun _ => (exp_pos _).le)
  rw [isProbabilityMeasure_iff_real, expo_eval _ MeasurableSet.univ, inter_univ,
    integral_exp_neg_Ioi, neg_zero, exp_zero]

lemma dual_expo {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    tail expo t₀ t = dual (fun r => 1-exp (-r)) t := by
  obtain ⟨r,hr,rfl⟩ := Loss.t_exists ht
  have he : Ioi (0:ℝ) ∩ {u | t₀ r < t₀ u} = Ioi r := by
    ext x
    exact ⟨fun h => (Loss.t_strict.lt_iff_lt hr.le (mem_Ioi.mp h.1).le).mp h.2,fun hx =>
      ⟨hr.trans hx, Loss.t_strict hr.le (hr.trans hx).le hx⟩⟩
  rw [tail,expo_eval _ (measurableSet_lt measurable_const Loss.t_cont.measurable),
    he,integral_exp_neg_Ioi,dual_lim_eq hr]

lemma J_parts (hg : g ∈ Ioo (0:ℝ) 1) : J g - g =
    ∫ t in Ioo (0:ℝ) 1, (kernelP g t)^2*dual (fun r => 1-exp (-r)) t := by
  have := expo_prob
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] (fun r => exp (-r)) :=
    Eventually.of_forall fun _ => (exp_pos _).le
  have he : J g = ∫ r, kernelP g (t₀ r) ∂expo :=
    (weighted_integral (measurable_id.neg.exp) hn (fun r => kernelP g (t₀ r))).symm
  have hs : ∀ᵐ u ∂expo, u ∈ Ioi (0:ℝ) :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  rw [he,int_parts hg expo Loss.t_cont.measurable (hs.mono fun _ hr => Cert.t₀_bounds (mem_Ioi.mp hr).le)]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by rw [dual_expo ht]

lemma weighted_int (hg : g ∈ Ioo (0:ℝ) 1) {f : ℝ → ℝ}
    (hf : AntitoneOn f (Icc 0 1)) :
    IntegrableOn (fun t => (kernelP g t)^2 * f t) (Ioo (0:ℝ) 1) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  exact (hf.mono (uIcc_of_le zero_le_one).subset).intervalIntegrable.continuousOn_mul
    (((Loss.kernel_cont hg).pow 2).mono (uIcc_of_le zero_le_one).subset)

lemma U_parts (hX : Regular X) (ha : Speeds a) (hg : g ∈ Ioo (0:ℝ) 1) :
    U X g a - g = ∫ t in Ioo (0:ℝ) 1, (kernelP g t)^2*dual (curve X a) t := by
  have := drop_prob hX ha
  have hi (i : Fin n) : IntegrableOn
      (fun t => a i*((kernelP g t)^2*tail (dropLaw X a i) (T X a) t)) (Ioo (0:ℝ) 1) := by
    refine (weighted_int hg ?_).const_mul _
    intro s _ t _ hst
    exact measureReal_mono (fun x hx => hst.trans_lt hx)
  calc
    _ = ∑ i, a i*((∫ r, kernelP g (T X a r) ∂dropLaw X a i)-g) := by
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,ha.2,one_mul,U,Ui]
    _ = ∫ t in Ioo (0:ℝ) 1, ∑ i, a i*((kernelP g t)^2*tail (dropLaw X a i) (T X a) t) := by
      rw [integral_finsetSum _ (fun i _ => hi i)]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_const_mul,int_parts hg _ (Choice.T_cont hX a).measurable
        ((drop_support hX ha i).mono fun _ hr => T_mem hX ha hr.1)]
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      dsimp only
      rw [dual_curve hX ha ht,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring

/-- Subtract the limiting identity before estimating, since q can be arbitrarily small. -/
theorem aggregate (hX : Regular X) (ha : Speeds a) (hg : g ∈ Ioo (0:ℝ) 1)
    (hJ : J g = 1) : (U X g a - 1)/q a =
    ∫ t in (0:ℝ)..1, (kernelP g t)^2*Z X a t := by
  have hi := weighted_int hg (Loss.dual_anti
    (F := curve X a) (fun _ hx => Loss.curve_le hX ha hx.le))
  have hj := weighted_int hg (Loss.dual_anti Loss.lim_le)
  rw [show U X g a - 1 = U X g a - g - (J g - g) by rw [hJ]; ring,
    U_parts hX ha hg,J_parts hg, ← integral_sub hi hj, ← integral_div,
    intervalIntegral.integral_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t _
  dsimp only
  rw [Z,← mul_sub, mul_div_assoc]

end Sharp.FO.Small
