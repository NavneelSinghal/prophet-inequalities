module

public import ProphetSecretary.Proofs.Games.FloorData
public import ProphetSecretary.Proofs.Games.ProphetLabelLaw
import Mathlib.Analysis.Normed.Group.Tannery

/-! Resetting low marks and restoring selected labels below a common cutoff. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud

namespace Sharp.PS.Floor
open Game

variable {G : Game} {i : ℕ} {b z : ℝ} {μ ν : Law}

private theorem low_nonneg (h : G.Extremal) (b : ℝ) (i : G.active) :
    0 ≤ ∫ x in Iic b, x ∂G.law i :=
  integral_nonneg_of_ae (ae_restrict_of_ae (h.1.1.choose_spec.2.2.1 i i.2).1.2.1)

private theorem low_le (h : G.Extremal) (b : ℝ) (i : G.active) :
    (∫ x in Iic b, x ∂G.law i) ≤ ∫ x, x ∂G.law i := by
  have ho := (h.1.1.choose_spec.2.2.1 i i.2).1
  exact integral_mono_measure Measure.restrict_le_self ho.2.1 ho.2.2

private theorem low_summable (h : G.Extremal) (hm : Small.Means G) (b : ℝ) :
    Summable fun i : G.active => ∫ x in Iic b, x ∂G.law i :=
  Summable.of_nonneg_of_le (low_nonneg h b) (low_le h b) hm.1

theorem allowance_tends (h : G.Extremal) (hm : Small.Means G) :
    Tendsto (allowance G) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hl (i : G.active) : Tendsto (fun b => ∫ x in Iic b, x ∂G.law i) (𝓝[>] 0) (𝓝 0) := by
    have ho := (h.1.1.choose_spec.2.2.1 i i.2).1
    have := ho.1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (.of_forall fun b => low_nonneg h b i) ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have hu : (∫ x in Iic b, x ∂G.law i) ≤ ∫ _ in Iic b, b ∂G.law i :=
      integral_mono_ae ho.2.2.integrableOn (integrable_const _) (ae_restrict_mem measurableSet_Iic)
    rw [setIntegral_const,smul_eq_mul] at hu
    exact hu.trans (mul_le_of_le_one_left (le_of_lt hb) measureReal_le_one)
  have hd (b : ℝ) (i : G.active) : ‖∫ x in Iic b, x ∂G.law i‖ ≤ ∫ x, x ∂G.law i := by
    rw [Real.norm_eq_abs,abs_of_nonneg (low_nonneg h b i)]
    exact low_le h b i
  have hs := tendsto_tsum_of_dominated_convergence
    (f := fun b (i : G.active) => ∫ x in Iic b, x ∂G.law i) (g := fun _ => 0)
    hm.1 hl (.of_forall hd)
  change Tendsto (fun b => b + ∑' i : G.active, ∫ x in Iic b, x ∂G.law i) (𝓝[>] 0) (𝓝 0)
  simpa only [tsum_zero,add_zero] using ht.add hs

private theorem reset_ok (ho : Offer μ) (hc : ∀ᵐ x ∂μ, x ≤ c) (b : ℝ) (hz : z ∈ Icc 0 c) :
    Offer (reset μ b z) ∧ ∀ᵐ x ∂reset μ b z, x ≤ c := by
  have := ho.1
  have hp : IsProbabilityMeasure (reset μ b z) := by
    refine ⟨?_⟩
    rw [reset,add_apply,Measure.restrict_apply_univ,smul_apply,smul_eq_mul,
      measure_univ,mul_one,← compl_Ioi,measure_add_measure_compl measurableSet_Ioi,measure_univ]
  have hs : ∀ᵐ x ∂reset μ b z, x ∈ Icc 0 c := by
    apply ae_add_measure_iff.mpr
    exact ⟨ae_restrict_of_ae (ho.2.1.and hc),Measure.ae_smul_measure (by simpa using hz) _⟩
  refine ⟨⟨hp,hs.mono fun _ hx => hx.1,Integrable.of_bound measurable_id.aestronglyMeasurable c ?_⟩,
    hs.mono fun _ hx => hx.2⟩
  filter_upwards [hs] with x hx
  simpa only [id_eq,Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2

private theorem high_reset (μ : Law) (hz : z ≤ b) :
    (reset μ b z).restrict (Ioi b) = μ.restrict (Ioi b) := by
  have hd : (Measure.dirac z).restrict (Ioi b) = 0 := by
    rw [Measure.restrict_eq_zero,Measure.dirac_apply,indicator_of_notMem
      (show z ∉ Ioi b from not_lt.mpr hz)]
  rw [reset,Measure.restrict_add,Measure.restrict_restrict_of_subset (Subset.rfl),
    Measure.restrict_smul,hd,smul_zero,add_zero]

private theorem low_reset (μ : Law) (hz : z ≤ b) :
    (∫ x in Iic b, x ∂reset μ b z) = μ.real (Iic b) * z := by
  have hd : (Measure.dirac z).restrict (Iic b) = Measure.dirac z :=
    Measure.restrict_eq_self_of_ae_mem (by simpa using hz)
  rw [reset,Measure.restrict_add,Measure.restrict_restrict measurableSet_Iic,Iic_inter_Ioi,
    Ioc_self,Measure.restrict_empty,zero_add,Measure.restrict_smul,hd,integral_smul_measure,
    integral_dirac,smul_eq_mul]
  rfl

private theorem stage_bounded (h : G.bounded c) (b : ℝ) (S : Set ℕ) (hu : ν ≤ G.ν) :
    (stage G b S ν).bounded c := by
  refine ⟨h.1,h.2.1,?_,h.2.2.2.1.filter_mono (ae_mono hu),
    (hu _).trans_lt h.2.2.2.2.1,?_⟩
  · intro j hj
    have ho := h.2.2.1 j hj
    simp only [stage]
    split
    · exact ho
    · exact reset_ok ho.1 ho.2 b ⟨le_rfl,h.1⟩
  · intro x hx
    refine lt_of_le_of_lt ?_ (h.2.2.2.2.2 x hx)
    rw [intensity,intensity,add_apply,add_apply,Measure.sum_apply _ measurableSet_Ioi,
      Measure.sum_apply _ measurableSet_Ioi]
    refine add_le_add (hu _) (tsum_le_tsum fun i => ?_)
    by_cases hi : i ∈ G.active
    · simp only [stage,hi,ite_true,Measure.restrict_apply measurableSet_Ioi,
        inter_eq_left.mpr (Ioi_subset_Ioi hx.le)]
      split
      · exact le_rfl
      · rw [reset,add_apply,smul_apply,Measure.dirac_apply,
          indicator_of_notMem (show (0:ℝ) ∉ Ioi x from not_lt.mpr hx.le),smul_zero,add_zero]
        exact Measure.restrict_le_self _
    · simp [stage,hi]

theorem stage_low (h : G.CompactGame) (hm : Small.Means G) (hb : 0 < b) (S : Set ℕ)
    (hl : G.ν.restrict (Ioi b) ≤ ν) (hu : ν ≤ G.ν) :
    G.lowChange b (allowance G b) (stage G b S ν) := by
  have hg := h.2.2.2.2.1
  have h0 : ν {0} = 0 := nonpos_iff_eq_zero.mp ((hu _).trans_eq h.1.1.2.2)
  have he : ν.restrict (Ioi b) = G.ν.restrict (Ioi b) := by
    refine le_antisymm (Measure.restrict_mono Subset.rfl hu) ?_
    have ht := Measure.restrict_mono (Subset.rfl (s := Ioi b)) hl
    rwa [Measure.restrict_restrict_of_subset Subset.rfl] at ht
  have hle (i : G.active) :
      (∫ x in Iic b, x ∂(stage G b S ν).law i) ≤ ∫ x in Iic b, x ∂G.law i := by
    simp only [stage]
    split
    · exact le_rfl
    · rw [low_reset _ hb.le,mul_zero]
      exact low_nonneg h.1 b i
  have hs : Summable fun i : G.active => ∫ x in Iic b, x ∂(stage G b S ν).law i := by
    refine Summable.of_nonneg_of_le ?_ hle (low_summable h.1 hm b)
    intro i
    exact integral_nonneg_of_ae (ae_restrict_of_ae ((stage_bounded hg b S hu).2.2.1 i i.2).1.2.1)
  refine ⟨⟨⟨c,stage_bounded hg b S hu⟩,h.1.1.2.1,h0⟩,rfl,rfl,?_,hu,he,?_,hs⟩
  · intro i _
    simp only [stage]
    split
    · rfl
    · exact high_reset _ hb.le
  · exact (hs.tsum_le_tsum hle (low_summable h.1 hm b)).trans (le_add_of_nonneg_left hb.le)

theorem self_low (h : G.CompactGame) (hm : Small.Means G) (hb : 0 < b) :
    G.lowChange b (allowance G b) G :=
  ⟨h.1.1,rfl,rfl,fun _ _ => rfl,le_rfl,rfl,le_add_of_nonneg_left hb.le,low_summable h.1 hm b⟩

theorem single_low (h : G.CompactGame) (hm : Small.Means G) (hb : 0 < b)
    (hb' : b ≤ c) (hi : i ∈ G.active) : G.lowChange b (allowance G b) (single G b i) := by
  have hg := h.2.2.2.2.1
  have ha : G.lowChange b (allowance G b) (blank G b) :=
    stage_low h hm hb ∅ le_rfl Measure.restrict_le_self
  obtain ⟨ho,hc⟩ := hg.2.2.1 i hi
  have := ho.1
  have hr := reset_ok ho hc b ⟨hb.le,hb'⟩
  have hs : (single G b i).bounded c :=
    Prophet.bounded_change (stage_bounded hg b ∅ Measure.restrict_le_self) i hr.1 hr.2
  let k : G.active := ⟨i,hi⟩
  have hz (j : G.active) (hj : j ≠ k) : (∫ x in Iic b, x ∂(single G b i).law j) = 0 := by
    have hn : (j : ℕ) ≠ i := fun hji => hj (Subtype.ext hji)
    simp [single,change,hn,blank,stage,low_reset _ hb.le]
  refine ⟨⟨⟨c,hs⟩,h.1.1.2.1,ha.1.2.2⟩,rfl,rfl,?_,ha.2.2.2.2.1,ha.2.2.2.2.2.1,?_,?_⟩
  · intro j hj
    by_cases hji : j = i
    · subst j
      simp only [single,change,Function.update_self]
      exact high_reset _ le_rfl
    · simp only [single,change,Function.update_of_ne hji]
      exact ha.2.2.2.1 j hj
  · rw [tsum_eq_single k hz]
    simp only [k,single,change,Function.update_self,low_reset _ (le_refl b)]
    exact (mul_le_of_le_one_left hb.le measureReal_le_one).trans
      (le_add_of_nonneg_right (tsum_nonneg (low_nonneg h.1 b)))
  · exact summable_of_ne_finset_zero (s := {k}) fun j hj => hz j (by simpa using hj)

end Sharp.PS.Floor
