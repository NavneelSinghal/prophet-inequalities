module

public import ProphetSecretary.Proofs.Games.CompactSum
public import ProphetSecretary.Proofs.Games.CompactProduct
public import ProphetSecretary.Proofs.Games.ProphetStreamTail

/-! Continuity of the expected maximum along the compactness subsequence.
At positive thresholds the stream above the threshold is finite. Its void
probability supplies exactly the exponential factor from the small labels. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Compact
open Game
variable {Γ : ℕ → Game} {N : Option ℕ} {F G : Game} {x B : ℝ}

theorem below_eq (h : G.bounded B) (hx : 0 < x) :
    Prophet.below G x = (∏' i, (1 - tail G x i)) * exp (-G.ν.real (Ioi x)) := by
  have hv : IsFiniteMeasure (G.ν.restrict (Ioi x)) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact (stream_le_intensity G _).trans_lt (h.2.2.2.2.2 x hx)
  have he : Slots.streamCDF G.ν x = Slots.streamCDF (G.ν.restrict (Ioi x)) x := by
    refine tprod_congr fun k => ?_
    have := band_finite h k
    rw [Slots.maxLaw_Iic _ hx.le,Slots.maxLaw_Iic _ hx.le,
      measureReal_restrict_apply measurableSet_Ioi,measureReal_restrict_apply measurableSet_Ioi,
      measureReal_restrict_apply (measurableSet_Ioi.inter (band_measurable k)),
      inter_eq_left.mpr inter_subset_left]
  have hm := Slots.maximum_Iic h hx.le
  rw [Measure.map_apply G.measurable_M measurableSet_Iic,he,Slots.streamCDF,
    (Slots.band_hasProd _ hx.le).tprod_eq,Slots.maxLaw_Iic _ hx.le,
    measureReal_restrict_apply measurableSet_Ioi,inter_self] at hm
  change (G.sample (G.M ⁻¹' Iic x)).toReal = _
  rw [hm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le, labelCDF_real h,
    tprod_subtype G.active (fun i => 1 - (G.law i).real (Ioi x))]
  congr 1
  apply tprod_congr
  intro i
  by_cases hi : i ∈ G.active
  · rw [mulIndicator_of_mem hi,tail,ite_eq_left hi]
  · rw [mulIndicator_of_notMem hi,tail,ite_eq_right hi,sub_zero]

theorem below_limit (h : Limit Γ N F) (hx : 0 < x)
    (ht : Tendsto (fun n => (Γ n).count x) atTop (𝓝 (F.count x)))
    (hl : ∀ i, Tendsto (fun n => tail (Γ n) x i) atTop (𝓝 (tail F x i))) :
    Tendsto (fun n => Prophet.below (Γ n) x) atTop (𝓝 (Prophet.below F x)) := by
  have hb (n : ℕ) := (h.rows.regular n).1
  have hs (n : ℕ) : HasSum (tail (Γ n) x) ((Γ n).count x) := by
    simpa [h.rows.stream n] using tail_sum (hb n) hx
  have ht' : Tendsto (fun n => ∑' i, tail (Γ n) x i) atTop (𝓝 (F.count x)) :=
    ht.congr (fun n => (hs n).tsum_eq.symm)
  have hg := tail_sum h.bounded hx
  have hp := product_limit (fun n => tail_mem (hb n) x)
    (fun n => (hs n).summable) hg.summable ht' hl (h.rows.tiny x hx)
  rw [hg.tsum_eq,sub_sub_cancel,← below_eq h.bounded hx] at hp
  exact hp.congr (fun n => by simp [below_eq (hb n) hx,h.rows.stream n])

theorem prophet_value (h : Limit Γ N F) (hc : c < 1) : 1 ≤ F.P := by
  have hb (n : ℕ) := (h.rows.regular n).1
  have hf : F.bounded 1 := by
    obtain ⟨_,hJ,ho,hν,h0,ht⟩ := h.bounded
    exact ⟨zero_le_one,hJ,fun i hi => ⟨(ho i hi).1,
      (ho i hi).2.mono fun _ hy => hy.trans hc.le⟩,
      hν.mono fun _ hy => ⟨hy.1,hy.2.trans hc.le⟩,h0,ht⟩
  have hi : Tendsto (fun n => ∫ t in Icc (0:ℝ) 1, Prophet.below (Γ n) t)
      atTop (𝓝 (∫ t in Icc (0:ℝ) 1, Prophet.below F t)) := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (Prophet.below_meas (hb n)).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro n
      filter_upwards with t
      have hh := Prophet.below_mem (hb n) t
      rw [Real.norm_of_nonneg hh.1]
      exact hh.2
    · have hμ : volume.restrict (Ioc (0:ℝ) 1) ≤ volume.restrict (Ioi 0) :=
        Measure.restrict_mono Ioc_subset_Ioi_self le_rfl
      filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_mono hμ h.converge] with t ht he
      exact below_limit h ht.1 he.1 he.2
  rw [Prophet.benchmark hf]
  apply ge_of_tendsto ((h.running.add_const 1).sub hi)
  exact Eventually.of_forall fun n => (Prophet.benchmark (hb n)) ▸ h.rows.prophet n

end Sharp.PS.Compact
