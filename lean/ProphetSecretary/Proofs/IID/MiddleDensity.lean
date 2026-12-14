module

public import ProphetSecretary.Proofs.IID.AdmissionProbability

/-! Selection density for admission rules given the two times at which a rank
becomes acceptable. This includes rules which ignore ranks above a cap. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.IID.Admission.Rule
open Ranked

variable {I : Ranked} {r : Rule} {θ S : ℝ → ℝ} {l v : ℝ}

theorem continuousOn_Φ (hr : r.Valid l) : ContinuousOn r.Φ (Icc 0 1) := by
  have hi : IntegrableOn r.b (uIcc 0 1) volume := by
    rw [uIcc_of_le zero_le_one]
    apply Integrable.of_bound hr.bm.aestronglyMeasurable l
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hr.b_mem t ht).1]
    exact (hr.b_mem t ht).2
  have h := intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_le zero_le_one] at h
  exact Real.continuous_exp.comp_continuousOn h.neg

private theorem late (hv : v ∈ Icc (0:ℝ) 1) (f : ℝ → ℝ) :
    (∫ t, (Ici v).indicator f t ∂uniform) = ∫ t in v..1, f t := by
  rw [uniform, setIntegral_indicator measurableSet_Ici,
    Measure.restrict_congr_set (EventuallyEqSet.rfl.inter Ioi_ae_eq_Ici.symm),
    Ioc_inter_Ioi, max_eq_right hv.1, intervalIntegral.integral_of_le hv.2]

theorem density_eq_of_mem (hr : r.Valid I.rate) (ht : r.Times l θ S)
    (hl : l ≤ I.rate) (hv : v ∈ Ioo (0:ℝ) l) : r.density θ S v = I.ℓ r.policy v := by
  let f := (Ici (θ v)).indicator (fun t => (1-t) * r.Φ t)
  let g := (Ici (S v)).indicator r.rejected
  have hf : Integrable f uniform := by
    have hc : ContinuousOn (fun t => (1-t) * r.Φ t) (Icc 0 1) :=
      (continuousOn_const.sub continuousOn_id).mul (continuousOn_Φ hr)
    exact ((hc.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self).indicator
      measurableSet_Ici
  have he : (fun t => I.acceptProb r.policy none (t,v)) =ᵐ[uniform] f+g := by
    have hu : ∀ᵐ t ∂uniform, t ∈ Ioo (0:ℝ) 1 := by
      rw [uniform, ← restrict_Ioo_eq_restrict_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hu] with t h
    rw [accept hr h ⟨hv.1, hv.2.trans_le hl⟩]
    simp only [f,g,Pi.add_apply,ind,indicator,mem_Ici,ht.bef t h v hv,ht.aft t h v hv]
    split_ifs <;> simp
  have hi : Integrable (fun t => I.acceptProb r.policy none (t,v)) uniform :=
    Integrable.of_bound ((measurable_accept (legal hr) none).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
        (.of_forall fun _ => I.accept_norm _ _)
  have hg : Integrable g uniform := by simpa using (hi.congr he).sub hf
  rw [ℓ_uniform, integral_congr_ae he, integral_add' hf hg, density]
  exact congrArg₂ (· + ·) (late (ht.θ_mem v (Ioo_subset_Icc_self hv)) _).symm
    (late (ht.S_mem v (Ioo_subset_Icc_self hv)) _).symm

theorem density_eq (hr : r.Valid I.rate) (ht : r.Times I.rate θ S) :
    r.density θ S =ᵐ[I.ranks] I.ℓ r.policy :=
  I.ranks_ae.mono fun _ hv => density_eq_of_mem hr ht le_rfl hv

end Sharp.IID.Admission.Rule
