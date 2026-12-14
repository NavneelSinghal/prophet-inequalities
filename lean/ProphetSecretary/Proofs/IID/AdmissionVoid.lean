module

public import ProphetSecretary.Proofs.IID.AdmissionData
public import ProphetSecretary.Proofs.Games.SlotsSuperpose

/-! The probability of seeing no admissible Poisson point before t. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.IID.Admission.Rule
open Ranked PS.Slots
variable {I : Ranked} {r : Rule} {s t : ℝ}

theorem region_meas (hr : r.Valid I.rate) (s t : ℝ) : MeasurableSet (r.region s t) :=
  (measurableSet_lt measurable_fst measurable_const).inter
    (measurableSet_le measurable_snd (Measurable.ite
      (measurableSet_lt measurable_const measurable_fst)
      (hr.am.comp measurable_fst) (hr.bm.comp measurable_fst)))

private theorem clear_eq (r : Rule) (s t : ℝ) :
    {w | r.clear s t w} = avoid (r.region s t) := by
  ext w
  simp only [clear,avoid,mem_ofPred_eq,disjoint_left]

theorem clear_meas (hr : r.Valid I.rate) (s t : ℝ) : MeasurableSet {w | r.clear s t w} := by
  rw [clear_eq]
  exact avoid_measurable (region_meas hr _ _)

private theorem ranks_mass {y : ℝ} (hy : y ∈ Icc 0 I.rate) : I.ranks.real (Iic y) = y := by
  rw [ranks,Measure.restrict_congr_set Ioo_ae_eq_Ioc,measureReal_restrict_apply measurableSet_Iic,
    inter_comm,Ioc_inter_Iic,inf_eq_right.mpr hy.2,volume_real_Ioc,sub_zero,max_eq_left hy.1]

private theorem region_mass (hr : r.Valid I.rate) (s : ℝ) (ht : t ∈ Icc 0 1) :
    (uniform.prod I.ranks).real (r.region s t) =
      ∫ x in (0:ℝ)..t, if s < x then r.a x else r.b x := by
  let f := fun x => if s < x then r.a x else r.b x
  have he : (uniform.prod I.ranks).real (r.region s t) =
      ∫ x, (Ioo 0 t).indicator f x ∂uniform := by
    have hm := region_meas hr s t
    have hi : Integrable ((r.region s t).indicator (1 : ℝ × ℝ → ℝ)) (uniform.prod I.ranks) :=
      (integrable_const (1:ℝ)).indicator hm
    rw [← integral_indicator_one hm, integral_prod _ hi]
    apply integral_congr_ae
    filter_upwards [show ∀ᵐ x ∂uniform, x ∈ Ioc (0:ℝ) 1 from
      ae_restrict_mem measurableSet_Ioc] with x hx
    by_cases hxt : x < t
    · rw [indicator_of_mem (show x ∈ Ioo (0:ℝ) t from ⟨hx.1,hxt⟩)]
      have hh : f x ∈ Icc 0 I.rate := by
        unfold f
        split
        · exact hr.a_mem _ (Ioc_subset_Icc_self hx)
        · exact hr.b_mem _ (Ioc_subset_Icc_self hx)
      refine Eq.trans ?_ ((integral_indicator_one measurableSet_Iic).trans (ranks_mass hh))
      apply integral_congr_ae
      exact .of_forall fun y => by simp [indicator,region,hxt,f]
    · rw [indicator_of_notMem (show x ∉ Ioo (0:ℝ) t from fun h => hxt h.2)]
      simp [indicator,region,hxt]
  rw [he,integral_indicator measurableSet_Ioo,uniform,
    Measure.restrict_restrict_of_subset (show Ioo (0:ℝ) t ⊆ Ioc 0 1 from
      fun _ hx => ⟨hx.1,hx.2.le.trans ht.2⟩),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc,intervalIntegral.integral_of_le ht.1]

theorem clear_prob (hr : r.Valid I.rate) (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    (batchLaw I.ranks).real {w | r.clear s t w} = if s < t then r.survive s t else r.Φ t := by
  rw [clear_eq,measureReal_def,avoid_probability _ (region_meas hr s t),
    ENNReal.toReal_ofReal (exp_pos _).le,region_mass hr s ht]
  let f := fun x => if s < x then r.a x else r.b x
  have he (v : ℝ) (hv : 0 ≤ v) (hle : v ≤ s) :
      (∫ x in (0:ℝ)..v, f x) = ∫ x in (0:ℝ)..v, r.b x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hv]
    exact fun x hx => ite_eq_right (not_lt.mpr (hx.2.trans hle))
  split
  · next hst =>
    have hm : Measurable f := Measurable.ite
      (measurableSet_lt measurable_const measurable_id) hr.am hr.bm
    have hi {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
        IntervalIntegrable f volume u v := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
      refine Integrable.of_bound hm.aestronglyMeasurable I.rate ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hu.trans hx.1.le,hx.2.trans hv⟩
      have hf : f x ∈ Icc 0 I.rate := by
        unfold f
        split
        · exact hr.a_mem _ hx'
        · exact hr.b_mem _ hx'
      rw [Real.norm_of_nonneg hf.1]
      exact hf.2
    have ha : (∫ x in s..t, f x) = ∫ x in s..t, r.a x := by
      apply intervalIntegral.integral_congr_ae
      rw [uIoc_of_le hst.le]
      exact .of_forall fun _ hx => ite_eq_left hx.1
    change exp (-(∫ x in (0:ℝ)..t, f x)) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi le_rfl hs.1 hs.2) (hi hs.1 hst.le ht.2),he s hs.1 le_rfl,ha,
      neg_add,exp_add,survive,Φ]
  · next hst =>
    exact congrArg (fun x => exp (-x)) (he t ht.1 (le_of_not_gt hst))

end Sharp.IID.Admission.Rule
