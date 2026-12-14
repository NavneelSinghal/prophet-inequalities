module

public import ProphetSecretary.Proofs.Games.SlotsSuperpose
import Mathlib.Tactic.Ring

/-! Independent thinning in the time dilation argument, ps/at.tex lines
581–586. For a fixed batch size, pair each point with its own uniform
draw. Avoiding A means all pairs miss A × [0,p] almost surely. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real ProbabilityTheory Filter
open scoped ENNReal NNReal Classical Sharp.Cloud

namespace Sharp.PS.Thin
open Cloud

def coins := Measure.infinitePi (fun _ : ℕ => uniform)

theorem coins_prob : IsProbabilityMeasure coins := by unfold coins; infer_instance

def kept (p : ℝ) (z : Batch × (ℕ → ℝ)) : Set (ℝ × ℝ) :=
  z.1.2 '' {i | i < z.1.1 ∧ z.2 i ≤ p}

theorem avoid_measurable (p : ℝ) {A : Set Point} (hA : MeasurableSet A) :
    MeasurableSet {z | Disjoint (kept p z) A} := by
  have he : {z | Disjoint (kept p z) A} =
      ⋂ i : ℕ, {z : Batch × (ℕ → ℝ) | i < z.1.1 ∧ z.2 i ≤ p ∧ z.1.2 i ∈ A}ᶜ := by
    ext z
    simp only [mem_ofPred_eq,mem_iInter,mem_compl_iff]
    constructor
    · rintro hd i ⟨hi,hp,ha⟩
      exact disjoint_left.mp hd ⟨i,⟨hi,hp⟩,rfl⟩ ha
    · intro hh
      refine disjoint_left.mpr ?_
      rintro _ ⟨i,⟨hi,hp⟩,rfl⟩ ha
      exact hh i ⟨hi,hp,ha⟩
  rw [he]
  refine .iInter fun i => MeasurableSet.compl ?_
  exact (measurableSet_lt measurable_const measurable_fst.fst).inter
    ((measurableSet_le ((measurable_pi_apply i).comp measurable_snd) measurable_const).inter
      (((measurable_pi_apply i).comp measurable_fst.snd) hA))

private theorem fixed_count (ρ : Measure Point) [IsProbabilityMeasure ρ]
    (p : ℝ) {A : Set Point} (hA : MeasurableSet A) (n : ℕ) :
    ((tape ρ).prod coins) {z | Disjoint (kept p ((n,z.1),z.2)) A} =
      ((ρ.prod uniform) (A ×ˢ Iic p)ᶜ)^n := by
  have := coins_prob
  let s := Finset.range n
  let f := fun (z : Tape × (ℕ → ℝ)) (i : s) => (z.1 i,z.2 i)
  have ht : MeasurePreserving s.restrict (tape ρ) (Measure.pi fun _ : s => ρ) :=
    ⟨by fun_prop, Measure.infinitePi_map_restrict _⟩
  have hc : MeasurePreserving s.restrict coins (Measure.pi fun _ : s => uniform) :=
    ⟨by fun_prop, Measure.infinitePi_map_restrict _⟩
  have mp : MeasurePreserving f ((tape ρ).prod coins)
      (Measure.pi fun _ : s => ρ.prod uniform) :=
    ((measurePreserving_arrowProdEquivProdArrow Point ℝ s
      (fun _ => ρ) (fun _ => uniform)).symm _).comp (ht.prod hc)
  have he : {z : Tape × (ℕ → ℝ) | Disjoint (kept p ((n,z.1),z.2)) A} =
      f ⁻¹' (univ.pi fun _ : s => (A ×ˢ Iic p)ᶜ) := by
    ext z
    simp only [mem_ofPred_eq,mem_preimage,Set.mem_pi,mem_univ,forall_const,
      mem_compl_iff,mem_prod,mem_Iic,f]
    constructor
    · intro hd i h
      exact disjoint_left.mp hd ⟨i.val,⟨Finset.mem_range.mp i.property,h.2⟩,rfl⟩ h.1
    · intro hh
      refine disjoint_left.mpr ?_
      rintro _ ⟨i,⟨hi,hp⟩,rfl⟩ ha
      exact hh ⟨i,Finset.mem_range.mpr hi⟩ ⟨ha,hp⟩
  rw [he,mp.measure_preimage (MeasurableSet.univ_pi
    (fun _ => (hA.prod measurableSet_Iic).compl)).nullMeasurableSet,Measure.pi_pi]
  simp [s]

theorem avoid_probability (ν : Law) [IsFiniteMeasure ν] {p : ℝ} (hp : p ∈ Icc 0 1)
    {A : Set Point} (hA : MeasurableSet A) :
    ((batchLaw ν).prod coins) {z | Disjoint (kept p z) A} =
      batchLaw (ENNReal.ofReal p • ν) (Slots.avoid A) := by
  have := coins_prob
  have : IsFiniteMeasure (ENNReal.ofReal p • ν) :=
    ⟨by rw [smul_apply,smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  let ρ := uniform.prod (normalize ν)
  let μ := poissonMeasure (ν univ).toNNReal
  let S := {z | Disjoint (kept p z) A}
  let g := fun z : ℕ × Tape × (ℕ → ℝ) => ((z.1,z.2.1),z.2.2)
  have mp : MeasurePreserving g (μ.prod ((tape ρ).prod coins)) ((batchLaw ν).prod coins) :=
    (measurePreserving_prodAssoc μ (tape ρ) coins).symm _
  have hs : MeasurableSet S := avoid_measurable p hA
  have he (n : ℕ) : ((tape ρ).prod coins) (Prod.mk n ⁻¹' (g ⁻¹' S)) =
      ((ρ.prod uniform) (A ×ˢ Iic p)ᶜ)^n := fixed_count ρ p hA n
  have hu : uniform.real (Iic p) = p := by
    rw [uniform,measureReal_restrict_apply measurableSet_Iic,inter_comm,Ioc_inter_Iic,
      min_eq_right hp.2,Real.volume_real_Ioc_of_le hp.1,sub_zero]
  rw [← mp.measure_preimage hs.nullMeasurableSet, Measure.prod_apply (mp.measurable hs)]
  simp_rw [he]
  rw [Slots.poisson_pgf _ _ (measure_ne_top _ _),ENNReal.coe_toNNReal_eq_toReal,
    Slots.avoid_probability _ hA]
  change ENNReal.ofReal (exp (-ν.real univ + ν.real univ * (ρ.prod uniform).real (A ×ˢ Iic p)ᶜ)) = _
  rw [measureReal_compl (hA.prod measurableSet_Iic),probReal_univ (μ:=ρ.prod uniform),
    measureReal_prod_prod,
    hu,Measure.prod_smul_right,point_factor ν]
  simp only [measureReal_def,smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hp.1,ρ]
  congr 2
  ring

end Sharp.PS.Thin
