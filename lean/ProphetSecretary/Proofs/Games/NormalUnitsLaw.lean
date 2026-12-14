module

public import ProphetSecretary.Proofs.Games.NormalUnits
import ProphetSecretary.Proofs.Games.ProphetStreamTail

/-! Positive scaling and permutation of labels preserve the game bounds.
The maximum distribution transforms by the same scaling at every positive
threshold, where the stream tail is finite even if its total mass is not. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Normalize
open Game

variable {G : Game} {i : ℕ} {B k x : ℝ}

private theorem stream_zero (G : Game) (i : ℕ) (hk : 0 < k) :
    (units G i k).ν {0} = G.ν {0} := by
  simp [units,Measure.map_apply (show Measurable (fun x : ℝ => k*x) by fun_prop)
    (measurableSet_singleton _),preimage,hk.ne']

private theorem tail_eq (G : Game) (i : ℕ) (hk : 0 < k) (hx : 0 ≤ x) :
    (units G i k).intensity (Ioi x) = G.intensity (Ioi (x/k)) := by
  have hm : Measurable (fun x : ℝ => k*x) := by fun_prop
  rw [intensity,intensity,add_apply,add_apply,Measure.sum_apply _ measurableSet_Ioi,
    Measure.sum_apply _ measurableSet_Ioi,units,Measure.map_apply hm measurableSet_Ioi,
    preimage_const_mul_Ioi₀ x hk]
  congr 1
  refine Eq.trans ?_ ((Equiv.swap 0 i).tsum_eq _)
  refine tsum_congr fun j => ?_
  by_cases hj : Equiv.swap 0 i j ∈ G.active
  · simp only [mem_preimage,hj,ite_true,Measure.restrict_apply measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hx),inter_eq_left.mpr (Ioi_subset_Ioi (div_nonneg hx hk.le)),
      Measure.map_apply hm measurableSet_Ioi,preimage_const_mul_Ioi₀ x hk]
  · simp [hj]

theorem units_bounded (h : G.bounded B) (hk : 0 < k) : (units G i k).bounded (k*B) := by
  have hm : Measurable (fun x : ℝ => k*x) := by fun_prop
  have hb (μ : Law) (hp : ∀ᵐ x ∂μ, x ∈ Icc 0 B) :
      ∀ᵐ x ∂μ.map (fun x => k*x), x ∈ Icc 0 (k*B) :=
    (ae_map_iff hm.aemeasurable measurableSet_Icc).mpr (hp.mono fun _ hx =>
      ⟨mul_nonneg hk.le hx.1,mul_le_mul_of_nonneg_left hx.2 hk.le⟩)
  refine ⟨mul_nonneg hk.le h.1,mul_nonneg hk.le h.2.1,?_,hb _ h.2.2.2.1,
    by rw [stream_zero G i hk]; exact h.2.2.2.2.1,?_⟩
  · intro j hj
    obtain ⟨ho,hu⟩ := h.2.2.1 (Equiv.swap 0 i j) hj
    have hh := hb _ (ho.2.1.and hu)
    refine ⟨⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr ho.1,
      hh.mono fun _ hx => hx.1,?_⟩,hh.mono fun _ hx => hx.2⟩
    exact (integrable_map_measure measurable_id.aestronglyMeasurable
      hm.aemeasurable).mpr (ho.2.2.const_mul k)
  · intro x hx
    rw [tail_eq G i hk hx.le]
    exact h.2.2.2.2.2 _ (div_pos hx hk)

theorem units_enlarged (h : G.Enlarged) (hk : 0 < k) : (units G i k).Enlarged := by
  obtain ⟨B,hB⟩ := h.1
  exact ⟨⟨_,units_bounded hB hk⟩,h.2.1,(stream_zero G i hk).trans h.2.2⟩

theorem units_count (h : G.finiteCount) (hk : 0 < k) : (units G i k).finiteCount := by
  rw [finiteCount,tail_eq G i hk le_rfl,zero_div]
  exact h

theorem units_under {n : ℕ} (h : G.underCount n) : (units G i k).underCount n := by
  let e := Equiv.swap 0 i
  have hn : (e ⁻¹' G.active).ncard = G.active.ncard := by
    rw [← ncard_image_of_injective _ e.injective,image_preimage_eq _ e.surjective]
  exact ⟨h.1.preimage e.injective.injOn,hn.trans_le h.2.1,by simp [units,h.2.2]⟩

private theorem labels_eq (h : G.bounded B) (hk : 0 < k) (i : ℕ) (x : ℝ) :
    Slots.labelCDF (units G i k) (k*x) = Slots.labelCDF G x := by
  have hm : Measurable (fun x : ℝ => k*x) := by fun_prop
  unfold Slots.labelCDF
  refine Eq.trans ?_ ((Equiv.swap 0 i).tprod_eq _)
  refine tprod_congr fun j => ?_
  by_cases hj : Equiv.swap 0 i j ∈ G.active
  · have := (h.2.2.1 _ hj).1.1
    have := (Measure.isProbabilityMeasure_map_iff (μ:=G.law (Equiv.swap 0 i j))
      hm.aemeasurable).mpr (h.2.2.1 _ hj).1.1
    simp only [clocks,Slots.below,units,mem_preimage,hj,ite_true,Measure.prod_prod,
      Measure.map_apply hm measurableSet_Iic,preimage_const_mul_Iic₀ _ hk,
      mul_div_cancel_left₀ x hk.ne']
  · simp only [clocks,Slots.below,units,mem_preimage,hj,ite_false]

private theorem stream_eq (h : G.bounded B) (hx : 0 < x) :
    Slots.streamCDF G.ν x = ENNReal.ofReal (exp (-G.ν.real (Ioi x))) := by
  have : IsFiniteMeasure (G.ν.restrict (Ioi x)) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact (stream_le_intensity G _).trans_lt (h.2.2.2.2.2 x hx)
  have he : Slots.streamCDF G.ν x = Slots.streamCDF (G.ν.restrict (Ioi x)) x := by
    refine tprod_congr fun j => ?_
    have := band_finite h j
    rw [Slots.maxLaw_Iic _ hx.le,Slots.maxLaw_Iic _ hx.le,measureReal_restrict_apply measurableSet_Ioi,
      measureReal_restrict_apply measurableSet_Ioi,
      measureReal_restrict_apply (measurableSet_Ioi.inter (band_measurable j)),
      inter_eq_left.mpr inter_subset_left]
  rw [he,Slots.streamCDF,(Slots.band_hasProd _ hx.le).tprod_eq,Slots.maxLaw_Iic _ hx.le,
    measureReal_restrict_apply measurableSet_Ioi,inter_self]

private theorem below_eq (h : G.bounded B) (hk : 0 < k) (i : ℕ) (hx : 0 < x) :
    Prophet.below (units G i k) (k*x) = Prophet.below G x := by
  have hu := units_bounded (i:=i) h hk
  have hy := mul_pos hk hx
  have he : (units G i k).ν (Ioi (k*x)) = G.ν (Ioi x) := by
    have hm : Measurable (fun x : ℝ => k*x) := by fun_prop
    rw [units,Measure.map_apply hm measurableSet_Ioi,preimage_const_mul_Ioi₀ _ hk,
      mul_div_cancel_left₀ x hk.ne']
  change ((units G i k).sample ((units G i k).M ⁻¹' Iic (k*x))).toReal =
    (G.sample (G.M ⁻¹' Iic x)).toReal
  rw [← Measure.map_apply (units G i k).measurable_M measurableSet_Iic,
    ← Measure.map_apply G.measurable_M measurableSet_Iic,
    Slots.maximum_Iic hu hy.le,Slots.maximum_Iic h hx.le,labels_eq h hk i x,
    stream_eq hu hy,stream_eq h hx,measureReal_def,he]
  rfl

theorem units_P (h : G.bounded B) (hk : 0 < k) : (units G i k).P = k * G.P := by
  have hu := units_bounded (i:=i) h hk
  have he := intervalIntegral.integral_comp_mul_left (a:=0) (b:=B)
    (Prophet.below (units G i k)) hk.ne'
  rw [mul_zero,intervalIntegral.integral_of_le h.1,intervalIntegral.integral_of_le hu.1,
    smul_eq_mul] at he
  have ha := setIntegral_congr_fun (μ:=volume) (f:=fun x => Prophet.below (units G i k) (k*x))
    (g:=Prophet.below G) (s:=Ioc 0 B) measurableSet_Ioc (fun _ hx => below_eq h hk i hx.1)
  rw [ha] at he
  rw [Prophet.benchmark hu,Prophet.benchmark h,integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc,he,mul_sub,mul_add,← mul_assoc,mul_inv_cancel₀ hk.ne',one_mul]
  rfl

end Sharp.PS.Normalize
