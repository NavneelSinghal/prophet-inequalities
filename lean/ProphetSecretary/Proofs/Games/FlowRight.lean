module

public import ProphetSecretary.Proofs.Games.Flow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Right derivatives for comparisons involving the positive part. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology

namespace Sharp.PS.Flow

/-- At a zero of D, dividing the positive part by a positive increment
commutes with taking the maximum. Its right derivative is therefore max d 0. -/
theorem pos_right {D : ℝ → ℝ} {d t : ℝ} (h : HasDerivAt D d t) :
    ∃ y, HasDerivWithinAt (fun s => pos (D s)) y (Ici t) t ∧
      (y = 0 ∧ D t ≤ 0 ∨ y = d ∧ 0 ≤ D t) := by
  rcases lt_trichotomy (D t) 0 with hn|hz|hp
  · have he : (fun s => pos (D s)) =ᶠ[𝓝 t] (fun _ => (0:ℝ)) :=
      (h.continuousAt.eventually (gt_mem_nhds hn)).mono fun _ hs => max_eq_right hs.le
    exact ⟨0,((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq he).hasDerivWithinAt,
      Or.inl ⟨rfl,hn.le⟩⟩
  · refine ⟨max d 0,?_,(max_choice d 0).elim (fun hd => Or.inr ⟨hd,hz.ge⟩)
      (fun hd => Or.inl ⟨hd,hz.le⟩)⟩
    have hs : Tendsto (slope D t) (𝓝[>] t) (𝓝 d) :=
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp h.hasDerivWithinAt
    rw [hasDerivWithinAt_iff_tendsto_slope,Ici_sdiff_left]
    refine (hs.max (tendsto_const_nhds (x := (0:ℝ)))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hst
    simp only [slope_def_field,hz,pos,max_self,sub_zero]
    simpa only [zero_div] using max_div_div_right (sub_nonneg.mpr (le_of_lt hst)) (D s) 0
  · have he : (fun s => pos (D s)) =ᶠ[𝓝 t] D :=
      (h.continuousAt.eventually (lt_mem_nhds hp)).mono fun _ hs => max_eq_left hs.le
    exact ⟨d,(h.congr_of_eventuallyEq he).hasDerivWithinAt,Or.inr ⟨rfl,hp.le⟩⟩

/-- Subtract the primitive of R and compare with a constant on [a,1]
for a positive a. Continuity at zero then removes the cutoff. -/
theorem integral_right {f R : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hR : ContinuousOn R (Ioo 0 1)) (hi : IntervalIntegrable R volume 0 1)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, ∃ d, HasDerivWithinAt f d (Ici t) t ∧ d ≤ R t) :
    f 1 ≤ f 0 + (∫ t in (0:ℝ)..1, R t) := by
  let g := fun t => f t - ∫ u in (0:ℝ)..t, R u
  have hc : ContinuousOn g (Icc 0 1) := by
    have hu := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    rw [uIcc_of_le zero_le_one] at hu
    exact hf.sub hu
  have hle (a : ℝ) (ha : a ∈ Ioc (0:ℝ) 1) : g 1 ≤ g a := by
    have hsub : Icc a 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha.1.le le_rfl
    refine image_le_of_liminf_slope_right_le_deriv_boundary (hc.mono hsub)
      (B := fun _ => g a) (B' := fun _ => 0) le_rfl continuousOn_const
      (fun t _ => (hasDerivAt_const t _).hasDerivWithinAt) ?_ (right_mem_Icc.mpr ha.2)
    intro t ht r hr
    have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨ha.1.trans_le ht.1,ht.2⟩
    obtain ⟨d,hf',hd'⟩ := hd t ht'
    have hti : IntervalIntegrable R volume 0 t := hi.mono_set (by
      rw [uIcc_of_le ht'.1.le,uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl ht'.2.le)
    have hI := intervalIntegral.integral_hasDerivAt_right hti
      (hR.stronglyMeasurableAtFilter isOpen_Ioo t ht')
      (hR.continuousAt (isOpen_Ioo.mem_nhds ht'))
    exact (hf'.sub hI.hasDerivWithinAt).liminf_right_slope_le
      ((sub_nonpos.mpr hd').trans_lt hr)
  have hz : (0:ℝ) ∈ closure (Ioc (0:ℝ) 1) := by
    rw [closure_Ioc zero_ne_one]
    exact left_mem_Icc.mpr zero_le_one
  have he : g 1 ≤ g 0 := continuousWithinAt_const.closure_le hz
    ((hc 0 (left_mem_Icc.mpr zero_le_one)).mono Ioc_subset_Icc_self) hle
  simpa only [g,intervalIntegral.integral_same,sub_zero] using sub_le_iff_le_add.mp
    (show f 1 - (∫ t in (0:ℝ)..1, R t) ≤ g 0 from he)

end Sharp.PS.Flow
