module

public import ProphetSecretary.Proofs.Games.NormalData
public import ProphetSecretary.Proofs.Games.ProphetLabelLaw

/-! The mean of the low principal marks gives a strictly lower atom. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Normalize
open Game

variable {G : Game} {d a : ℝ}

private theorem reset_prob (μ : Law) [IsProbabilityMeasure μ] (a z : ℝ) :
    IsProbabilityMeasure (Floor.reset μ a z) := by
  refine ⟨?_⟩
  rw [Floor.reset,add_apply,Measure.restrict_apply_univ,smul_apply,smul_eq_mul,
    measure_univ,mul_one,← compl_Ioi,measure_add_measure_compl measurableSet_Ioi,measure_univ]

private theorem mean_lt (h : Ready G d) (hd : d < a) : atom G a < a := by
  have ho := (h.bound.2.2.1 0 h.active).1
  have := ho.1
  have hp : 0 < (G.law 0).real (Iic a) :=
    ENNReal.toReal_pos (h.near a hd).ne' (measure_ne_top _ _)
  have hi : Integrable (fun x => a-x) ((G.law 0).restrict (Iic a)) :=
    (integrable_const a).sub ho.2.2.integrableOn
  have hn : 0 ≤ᵐ[(G.law 0).restrict (Iic a)] (fun x => a-x) :=
    (ae_restrict_mem measurableSet_Iic).mono fun _ hx => sub_nonneg.mpr hx
  have he : 0 < ∫ x in Iic a, a-x ∂G.law 0 := by
    refine (integral_pos_iff_support_of_nonneg_ae hn hi).mpr ?_
    obtain ⟨b,hb,hba⟩ := exists_between hd
    have hu : 0 < (G.law 0).restrict (Iic a) (Iic b) := by
      rw [Measure.restrict_apply measurableSet_Iic,inter_eq_left.mpr (Iic_subset_Iic.mpr hba.le)]
      exact h.near b hb
    exact hu.trans_le (measure_mono fun x hx => (sub_pos.mpr ((mem_Iic.mp hx).trans_lt hba)).ne')
  rw [integral_sub (integrable_const _) (show Integrable (fun x : ℝ => x)
    ((G.law 0).restrict (Iic a)) from ho.2.2.integrableOn),setIntegral_const,smul_eq_mul,
    mul_comm] at he
  exact (div_lt_iff₀ hp).mpr (sub_pos.mp he)

theorem atom_bounds (h : Ready G d) (hd : d < a) :
    0 < atom G a ∧ atom G a < a ∧ atom G a ≤ G.V ∧
    0 < ((collapse G a).law 0).real {atom G a} ∧
    (∀ᵐ x ∂(collapse G a).law 0, x = atom G a ∨ x ∈ Ioc a G.V) := by
  obtain ⟨ho,hu⟩ := h.bound.2.2.1 0 h.active
  have := ho.1
  have hp : 0 < (G.law 0).real (Iic a) :=
    ENNReal.toReal_pos (h.near a hd).ne' (measure_ne_top _ _)
  have hl : (∫ _ in Iic a, d ∂G.law 0) ≤ ∫ x in Iic a, x ∂G.law 0 :=
    integral_mono_ae (integrable_const _) ho.2.2.integrableOn (ae_restrict_of_ae h.low)
  have hv : (∫ x in Iic a, x ∂G.law 0) ≤ ∫ _ in Iic a, G.V ∂G.law 0 :=
    integral_mono_ae ho.2.2.integrableOn (integrable_const _) (ae_restrict_of_ae hu)
  rw [setIntegral_const,smul_eq_mul,mul_comm] at hl hv
  refine ⟨h.pos.trans_le ((le_div_iff₀ hp).mpr hl),mean_lt h hd,(div_le_iff₀ hp).mpr hv,?_⟩
  simp only [collapse,change,Function.update_self]
  have := reset_prob (G.law 0) a (atom G a)
  constructor
  · refine ENNReal.toReal_pos (ne_of_gt ?_) (measure_ne_top _ _)
    rw [Floor.reset,add_apply,smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem
      (mem_singleton _),mul_one]
    exact (h.near a hd).trans_le (le_add_left le_rfl)
  · apply ae_add_measure_iff.mpr
    refine ⟨?_,Measure.ae_smul_measure (by simp) _⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae hu] with x hx hx'
    exact Or.inr ⟨hx,hx'⟩

theorem collapse_bound (h : Ready G d) (hd : d < a) :
    (collapse G a).bounded G.V ∧ (collapse G a).finiteCount := by
  have := (h.bound.2.2.1 0 h.active).1.1
  obtain ⟨hp,ha,hv,_,ht⟩ := atom_bounds h hd
  simp only [collapse,change,Function.update_self] at ht
  have := reset_prob (G.law 0) a (atom G a)
  have hh : ∀ᵐ x ∂Floor.reset (G.law 0) a (atom G a), x ∈ Icc 0 G.V := by
    filter_upwards [ht] with x hx
    rcases hx with rfl|hx
    · exact ⟨hp.le,hv⟩
    · exact ⟨(hp.trans (ha.trans hx.1)).le,hx.2⟩
  have ho : Offer (Floor.reset (G.law 0) a (atom G a)) := by
    refine ⟨inferInstance,hh.mono fun _ hx => hx.1,
      Integrable.of_bound measurable_id.aestronglyMeasurable G.V ?_⟩
    filter_upwards [hh] with x hx
    simpa only [id_eq,Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2
  refine ⟨Prophet.bounded_change h.bound 0 ho (hh.mono fun _ hx => hx.2),?_⟩
  have hf := h.finite
  rw [finiteCount,intensity,add_apply,Measure.sum_apply _ measurableSet_Ioi] at hf ⊢
  rw [tsum_eq_add_tsum_ite 0]
  refine ENNReal.add_lt_top.mpr ⟨(ENNReal.add_lt_top.mp hf).1,ENNReal.add_lt_top.mpr ⟨?_,?_⟩⟩
  · simp only [collapse,change,Function.update_self]
    split_ifs
    · exact measure_lt_top _ _
    · simp
  · refine lt_of_le_of_lt (tsum_le_tsum ?_) (ENNReal.add_lt_top.mp hf).2
    intro i
    by_cases hi : i = 0
    · simp [hi]
    · simp [collapse,change,hi]

end Sharp.PS.Normalize
