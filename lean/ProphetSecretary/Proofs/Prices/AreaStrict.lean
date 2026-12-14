module

public import ProphetSecretary.Proofs.Prices.AreaStrictPending
import ProphetSecretary.Proofs.Games.FloorR

/-! Strict increase of the principal trial acceptance probability from d,
as used in the proof of ran:area. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Area
open Game PS

variable {E : Normal} {x t : ℝ} {S : Set ℕ}

private def takes (E : Normal) (x : ℝ) :=
  {z : Sample × ℝ | E.G.H 1 z.2 z.1 ∧ E.G.W 1 (max 0 (min 1 z.2)) z.1 < x}

private theorem meas (h : E.valid) (x : ℝ) : MeasurableSet (takes E x) :=
  (measurableSet_setOfPred.mpr (measurable_H h.2.2.2.1 h.1.1.2.1 1)).inter
    (measurableSet_lt (measurable_W h.2.2.2.1 h.1.1.2.1 1) measurable_const)

private theorem prob_R (h : E.valid) (x : ℝ) :
    E.G.R 1 x = (E.G.sample.prod uniform).real (takes E x) := by
  have := sample_prob h.2.2.2.1
  rw [← ENNReal.toReal_ofReal (Floor.R_nonneg _ _ _),Cal.R_lintegral h.2.2.2.1 h.1.1.2.1,
    measureReal_def,Measure.prod_apply_symm (meas h x)]
  congr 1
  apply lintegral_congr_ae
  have hu : ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  filter_upwards [hu] with t ht
  rw [← setLIntegral_one,← lintegral_indicator (measurable_prodMk_right (meas h x))]
  apply lintegral_congr
  intro w
  simp only [indicator,mem_preimage,takes,mem_ofPred_eq,W_clamp _ _ _ (Ioc_subset_Icc_self ht)]

theorem strict_R (h : E.valid) (_hb : E.d < top E)
    (hx : E.d < x) (hxt : x ≤ top E) (hm : E.Mo < 1) :
    E.G.R 1 E.d < E.G.R 1 x := by
  have := sample_prob h.2.2.2.1
  have hs : takes E E.d ⊆ takes E x := fun _ hz => ⟨hz.1,hz.2.trans hx⟩
  rw [prob_R h x,prob_R h E.d,← sub_pos,← measureReal_sdiff hs (meas h E.d)]
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  intro hz
  have ha := measure_eq_zero_iff_ae_notMem.mp hz
  have hw := Measure.ae_ae_of_ae_prod ((Slots.swap_mp uniform E.G.sample).quasiMeasurePreserving.ae ha)
  obtain ⟨S,hS,t,ht,hp⟩ := inside h hx hxt hm
  let A := {u ∈ Ioo (0:ℝ) 1 | E.G.v S (1-u) ∈ Ioo E.d x}
  have hn : A ∈ 𝓝 t := by
    have hu : 1-t ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
    have hv := (Cut.continuous_v h.2.2.2.1 h.1.1.2.1 S).continuousAt
      (Icc_mem_nhds hu.1 hu.2)
    exact inter_mem (Ioo_mem_nhds ht.1 ht.2)
      ((hv.comp (continuousAt_const.sub continuousAt_id)).preimage_mem_nhds
        (Ioo_mem_nhds hp.1 hp.2))
  have hpos : 0 < uniform A := by
    rw [uniform,← restrict_Ioo_eq_restrict_Ioc]
    exact lt_of_lt_of_le (volume.measure_pos_of_mem_nhds hn)
      (by rw [Measure.restrict_apply' measurableSet_Ioo,inter_eq_left.mpr
        (show A ⊆ Ioo (0:ℝ) 1 from fun _ hu => hu.1)])
  obtain ⟨u,hu,hw'⟩ : ∃ u ∈ A, ∀ᵐ w ∂E.G.sample, (w,u) ∉ takes E x \ takes E E.d := by
    by_contra! hne
    exact hpos.ne' (measure_eq_zero_iff_ae_notMem.mpr
      (hw.mono fun u hu ha => hne u ha hu))
  apply (reach_inside h hS hu.1 hu.2).ne'
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hw'] with w hw''
  rintro ⟨hh,hlo,hhi⟩
  apply hw''
  simp only [Set.mem_sdiff,takes,mem_ofPred_eq,W_clamp _ _ _ (Ioo_subset_Icc_self hu.1)]
  exact ⟨⟨hh,hhi⟩,fun he => hlo.not_ge he.2.le⟩

end Sharp.Prices.Area
