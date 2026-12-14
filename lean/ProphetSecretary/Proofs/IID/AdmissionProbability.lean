module

public import ProphetSecretary.Proofs.IID.AdmissionProbabilityPath
public import ProphetSecretary.Proofs.IID.AdmissionVoid
public import ProphetSecretary.Proofs.IID.AdmissionLegal

/-! Integrate the conditional void probabilities over the independent
anchor clock. The two parts of the insertion probability correspond to
an anchor still pending, and an earlier anchor that was rejected. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.IID.Admission.Rule
open Ranked

variable {I : Ranked} {r : Rule} {s t v : ℝ}

private theorem times (u : ℝ) : ∀ᵐ s ∂uniform, s ∈ Ioo (0:ℝ) 1 ∧ s ≠ u := by
  refine Eventually.and ?_ ?_
  · rw [uniform,← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  · rw [ae_iff]; simp [uniform]

private theorem average {P : Experiment → Prop} (hp : MeasurableSet {z | P z})
    (g : ℝ → ℝ)
    (hg : ∀ᵐ s ∂uniform, ∀ u : ℝ, (batchLaw I.ranks).real {w | P (s,u,w)} = g s) :
    Integrable g uniform ∧ prob (I.draws none) P = ∫ s, g s ∂uniform := by
  let f : Experiment → ℝ := {z | P z}.indicator 1
  have hi : Integrable f (uniform.prod (uniform.prod (batchLaw I.ranks))) :=
    (integrable_const (1:ℝ)).indicator hp
  have he : (fun s => ∫ z, f (s,z) ∂uniform.prod (batchLaw I.ranks)) =ᵐ[uniform] g := by
    filter_upwards [hg] with s hs
    have hm : MeasurableSet {z : ℝ × Batch | P (s,z)} := measurable_prodMk_left hp
    have hj : Integrable (fun z => f (s,z)) (uniform.prod (batchLaw I.ranks)) :=
      (integrable_const (1:ℝ)).indicator hm
    rw [integral_prod _ hj]
    refine Eq.trans ?_ (show (∫ _ : ℝ, g s ∂uniform) = g s by simp)
    refine integral_congr_ae (.of_forall fun u => ?_)
    have hm' : MeasurableSet {w | P (s,u,w)} := measurable_prodMk_left hm
    exact (integral_indicator_one (μ := batchLaw I.ranks) hm').trans (hs u)
  exact ⟨hi.integral_prod_left.congr he,(integral_indicator_one
    (μ := I.draws none) hp).symm.trans ((integral_prod _ hi).trans (integral_congr_ae he))⟩

private theorem early_integral (ht : t ∈ Icc (0:ℝ) 1) (f : ℝ → ℝ) :
    (∫ s, (Iio t).indicator f s ∂uniform) = ∫ s in (0:ℝ)..t, f s := by
  rw [uniform,setIntegral_indicator measurableSet_Iio,
    Measure.restrict_congr_set (Filter.EventuallyEqSet.rfl.inter Iio_ae_eq_Iic),
    Ioc_inter_Iic,inf_eq_right.mpr ht.2,intervalIntegral.integral_of_le ht.1]

private theorem late_integral (ht : 0 ≤ t) (f : ℝ → ℝ) :
    (∫ s, (Ioi t).indicator f s ∂uniform) = ∫ s in Ioc t 1, f s := by
  rw [uniform,setIntegral_indicator measurableSet_Ioi,Ioc_inter_Ioi,max_eq_right ht]

theorem beta (hr : r.Valid I.rate) : I.β r.policy = r.anchor := by
  have hm : MeasurableSet {z | source (I.chosen r.policy z) = 1} :=
    measurableSet_eq_fun (legal hr).1.snd.fst measurable_const
  refine (average (I := I) hm ((Ioi r.h).indicator r.Φ) ?_).2.trans ?_
  swap
  · rw [late_integral hr.h_mem.1,anchor,intervalIntegral.integral_of_le hr.h_mem.2]
  filter_upwards [times r.h] with s hs u
  have he : {w | source (I.chosen r.policy (s,u,w)) = 1} =ᵐ[batchLaw I.ranks]
      {w | r.h ≤ s ∧ r.clear s s w} :=
    (ranks_sound I s).mono fun _ hw => anchor_iff I r u hw
  rw [measureReal_congr he]
  rcases hs.2.lt_or_gt with hh|hh
  · simp [hh.not_ge,hh.not_gt,indicator]
  · have hs' := Ioo_subset_Icc_self hs.1
    simp [hh.le,hh,indicator,clear_prob hr hs' hs']

theorem miss (hr : r.Valid I.rate) : I.miss r.policy = r.rejected 1 := by
  have hm : MeasurableSet {z | I.chosen r.policy z = expiry} :=
    measurableSet_eq_fun (legal hr).1 measurable_const
  refine (average (I := I) hm ((Iio r.h).indicator (fun s => r.survive s 1)) ?_).2.trans ?_
  swap
  · rw [early_integral hr.h_mem,rejected,min_eq_right hr.h_mem.2]
  filter_upwards [times r.h] with s hs u
  have he : {w | I.chosen r.policy (s,u,w) = expiry} =ᵐ[batchLaw I.ranks]
      {w | s < r.h ∧ r.clear s 1 w} :=
    (ranks_sound I s).mono fun _ hw => miss_iff I r u hw hs.1.2
  rw [measureReal_congr he]
  have hs' := Ioo_subset_Icc_self hs.1
  by_cases hh : s < r.h
  · simp [hh,indicator,clear_prob hr hs' (right_mem_Icc.mpr zero_le_one),hs.1.2]
  · simp [hh,indicator]

theorem accept (hr : r.Valid I.rate) (ht : t ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo 0 I.rate) :
    I.acceptProb r.policy none (t,v) =
      ind (v ≤ r.b t) * ((1-t)*r.Φ t) + ind (v ≤ r.a t)*r.rejected t := by
  let f := (Ioi t).indicator (fun _ => ind (v ≤ r.b t) * r.Φ t)
  let g := (Iio (min t r.h)).indicator (fun s => ind (v ≤ r.a t) * r.survive s t)
  have hm : MeasurableSet {z | I.hit r.policy z (t,v)} :=
    (measurable_hit (legal hr)).preimage (measurable_id.prodMk measurable_const)
  have ht' := Ioo_subset_Icc_self ht
  have hh : ∀ᵐ s ∂uniform, ∀ u : ℝ, (batchLaw I.ranks).real
      {w | I.hit r.policy (s,u,w) (t,v)} = (f+g) s := by
    filter_upwards [times t] with s hs u
    have he : {w | I.hit r.policy (s,u,w) (t,v)} =ᵐ[batchLaw I.ranks]
        {w | (r.h ≤ s → t ≤ s) ∧ r.clear s t w ∧ v ≤ if s < t then r.a t else r.b t} :=
      ((ranks_sound I s).and (ranks_sound I t)).mono fun _ hw =>
        accept_iff I r u hw.1 hw.2 ht.2.le hs.2 v
    rw [measureReal_congr he]
    have hs' := Ioo_subset_Icc_self hs.1
    rcases hs.2.lt_or_gt with h|h
    · by_cases ha : v ≤ r.a t <;> by_cases he : s < r.h <;>
        simp [Pi.add_apply,ind,indicator,f,g,h,h.not_gt,h.not_ge,ha,he,
          clear_prob hr hs' ht']
    · by_cases hb : v ≤ r.b t <;>
        simp [Pi.add_apply,ind,indicator,f,g,h,h.le,h.not_gt,hb,clear_prob hr hs' ht']
  obtain ⟨hi,he⟩ := average hm (f+g) hh
  have hf : Integrable f uniform := (integrable_const _).indicator measurableSet_Ioi
  have hg : Integrable g uniform := by simpa using hi.sub hf
  have hmin : min t r.h ∈ Icc 0 1 :=
    ⟨le_min ht.1.le hr.h_mem.1,(min_le_left _ _).trans ht.2.le⟩
  have hgood : (t,v) ∈ Ioo (0:ℝ) 1 ×ˢ Ioo 0 I.rate ∧ (none : Option ℝ) ≠ some (t,v).1 :=
    ⟨⟨ht,hv⟩,by simp⟩
  rw [acceptProb,ite_eq_left hgood]
  refine he.trans ?_
  rw [integral_add' hf hg]
  unfold f g
  rw [late_integral ht.1.le,early_integral hmin,setIntegral_const,smul_eq_mul,volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr ht.2.le),intervalIntegral.integral_const_mul,rejected]
  ring

end Sharp.IID.Admission.Rule
