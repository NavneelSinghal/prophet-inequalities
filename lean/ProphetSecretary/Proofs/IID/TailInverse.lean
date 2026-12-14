module

public import ProphetSecretary.Proofs.IID.Prophet
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal

namespace Sharp.IID

namespace Tail

variable (ν : Law) [IsFiniteMeasure ν]

/-- Generalized inverse of the strict tail, for positive ranks. -/
def levels (v : ℝ) := insert 0 {x | v < ν.real (Ioi x)}
def quantile (v : ℝ) := if 0 < v then sSup (levels ν v) else 0

theorem bounded {v : ℝ} (hv : 0 < v) : BddAbove (levels ν v) := by
  have ht := (ENNReal.tendsto_toReal (measure_ne_top ν univ)).comp (tendsto_measure_Iic_atTop ν)
  obtain ⟨x,hx,hx'⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (ht.eventually (lt_mem_nhds (show ν.real univ - v < ν.real univ from sub_lt_self _ hv)))).exists
  have hs : ν.real (Ioi x) < v := by
    change ν.real univ - v < ν.real (Iic x) at hx'
    rw [← compl_Iic, measureReal_compl measurableSet_Iic]
    linarith
  refine ⟨x, ?_⟩
  rintro y (rfl | hy)
  · exact hx
  · exact le_of_not_gt fun h => (hy.trans_le
      (measureReal_mono (Ioi_subset_Ioi h.le))).not_ge hs.le

theorem quantile_nn (v : ℝ) : 0 ≤ quantile ν v := by
  unfold quantile
  split_ifs with h
  · exact le_csSup (bounded ν h) (mem_insert _ _)
  · exact le_rfl

theorem strict_tail {z v : ℝ} (hz : 0 ≤ z) (hv : 0 < v) :
    z < quantile ν v ↔ v < ν.real (Ioi z) := by
  rw [quantile, ite_eq_left hv]
  constructor
  · intro h
    obtain ⟨x,hx,hzx⟩ := exists_lt_of_lt_csSup (insert_nonempty _ _) h
    rcases hx with rfl | hx
    · exact (hz.not_gt hzx).elim
    · exact hx.trans_le (measureReal_mono (Ioi_subset_Ioi hzx.le))
  · intro h
    obtain ⟨u,hu,hu',ht⟩ := exists_seq_strictAnti_tendsto z
    have he : (⋃ n, Ioi (u n)) = Ioi z := by
      refine Set.Subset.antisymm (iUnion_subset fun n => Ioi_subset_Ioi (hu' n).le) ?_
      intro y hy
      obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (show z < y from hy))).exists
      exact mem_iUnion.mpr ⟨n,hn⟩
    have hm : Monotone (fun n => Ioi (u n)) := fun i j hij =>
      Ioi_subset_Ioi (hu.antitone hij)
    have hl := tendsto_measure_iUnion_atTop (μ := ν) hm
    rw [he] at hl
    obtain ⟨n,hn⟩ := (((ENNReal.tendsto_toReal (measure_ne_top ν _)).comp hl).eventually
      (lt_mem_nhds h)).exists
    exact (hu' n).trans_le (le_csSup (bounded ν hv) (Or.inr hn))

theorem measurable_quantile : Measurable (quantile ν) := by
  apply measurable_of_Ioi
  intro z
  rcases lt_or_ge z 0 with hz | hz
  · rw [show (quantile ν) ⁻¹' Ioi z = univ from eq_univ_of_forall (fun v =>
      hz.trans_le (quantile_nn ν v))]
    exact MeasurableSet.univ
  · suffices (quantile ν) ⁻¹' Ioi z = Ioo 0 (ν.real (Ioi z)) by
      rw [this]
      exact measurableSet_Ioo
    ext v
    change z < quantile ν v ↔ _
    by_cases hv : 0 < v
    · rw [strict_tail ν hz hv]
      exact ⟨fun h => ⟨hv,h⟩, fun h => h.2⟩
    · simp [quantile,hv,hz.not_gt]

theorem quantile_map (hn : ∀ᵐ x ∂ν, 0 ≤ x) :
    (volume.restrict (Ioo (0:ℝ) (ν.real univ))).map (quantile ν) = ν := by
  let μ : Law := volume.restrict (Ioo (0:ℝ) (ν.real univ))
  have : IsFiniteMeasure μ := by unfold μ; infer_instance
  have ht : μ univ = ν univ := by
    simp [μ, Real.volume_Ioo, Measure.real, ENNReal.ofReal_toReal (measure_ne_top ν univ)]
  apply Measure.ext_of_Iic
  intro z
  have hq := measurable_quantile ν
  rcases lt_or_ge z 0 with hz | hz
  · rw [Measure.map_apply hq measurableSet_Iic,
      show (quantile ν) ⁻¹' Iic z = ∅ from eq_empty_of_forall_notMem
        (fun v => (hz.trans_le (quantile_nn ν v)).not_ge), measure_empty]
    exact (measure_eq_zero_iff_ae_notMem.mpr (hn.mono fun _ h => (hz.trans_le h).not_ge)).symm
  · have hs : (quantile ν) ⁻¹' Ioi z ∩ Ioo (0:ℝ) (ν.real univ) = Ioo 0 (ν.real (Ioi z)) := by
      ext v
      exact ⟨fun h => ⟨h.2.1,(strict_tail ν hz h.2.1).mp h.1⟩,
        fun h => ⟨(strict_tail ν hz h.1).mpr h.2,h.1,
          h.2.trans_le (measureReal_mono (subset_univ _))⟩⟩
    rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
      measure_compl measurableSet_Ioi (measure_ne_top _ _),
      Measure.map_apply hq MeasurableSet.univ, preimage_univ, ht, Measure.map_apply hq measurableSet_Ioi,
      Measure.restrict_apply (hq measurableSet_Ioi), hs, volume_Ioo, sub_zero, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top ν _)]

theorem representation {d : ℝ} (hd : 0 ≤ d) (hp : 0 < ν univ)
    (hh : ∀ᵐ x ∂ν, d < x) (hi : Integrable id ν) :
    ∃ I : Ranked, I.d = d ∧ I.ν = ν := by
  have hq := measurable_quantile ν
  have he := quantile_map ν (hh.mono fun _ h => hd.trans h.le)
  refine ⟨⟨d, ν.real univ, quantile ν, hd, ENNReal.toReal_pos hp.ne' (measure_ne_top ν _),
    hq, ?_, ?_, ?_⟩, rfl, he⟩
  · intro v hv w hw h
    rw [quantile, quantile, ite_eq_left hw.1, ite_eq_left hv.1]
    apply csSup_le_csSup (bounded ν hv.1) (insert_nonempty _ _)
    rintro x (rfl | hx)
    · exact mem_insert _ _
    · exact Or.inr (h.trans_lt hx)
  · exact (ae_map_iff hq.aemeasurable measurableSet_Ioi).mp (by rw [he]; exact hh)
  · exact (integrable_map_measure measurable_id.aestronglyMeasurable hq.aemeasurable).mp
      (by rw [he]; exact hi)

end Tail
end Sharp.IID
