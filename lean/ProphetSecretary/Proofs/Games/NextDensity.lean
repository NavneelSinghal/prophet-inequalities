module

public import ProphetSecretary.Proofs.Games.NextAfter

/-! Probability of reaching a first observation. Before time t each
active label independently survives with probability 1-t, and the Poisson
batch contributes the probability that the elapsed interval is empty. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Next
open Game

variable {G : Game} {B t : ℝ}

private theorem labels_mass (h : G.bounded B) (ha : G.active.Finite) (ht : t ∈ Ico 0 1) :
    (Measure.infinitePi G.clocks) (afterLabels G t) =
      ENNReal.ofReal (1-t)^G.active.ncard := by
  have := clocks_prob h
  rw [← Measure.restrict_apply_univ,labels_map h ha ht,smul_apply,smul_eq_mul,
    Measure.map_apply (shifted_meas G t) MeasurableSet.univ,preimage_univ,measure_univ,mul_one]

private theorem batch_mass (ν : Law) [IsFiniteMeasure ν] (ht : t ∈ Ico 0 1) :
    batchLaw ν (afterBatch t) = ENNReal.ofReal (exp (-(ν.real univ)*t)) := by
  have he : afterBatch t = Slots.avoid (Iic t ×ˢ univ) := by
    ext b
    simp [Slots.avoid,afterBatch,disjoint_left]
  have hu : uniform.real (Iic t) = t := by
    rw [uniform,measureReal_restrict_apply measurableSet_Iic,inter_comm,Ioc_inter_Iic,
      inf_eq_right.mpr ht.2.le,Real.volume_real_Ioc,sub_zero,max_eq_left ht.1]
  have hp : (uniform.prod ν).real (Iic t ×ˢ univ) = t * ν.real univ := by
    rw [measureReal_def,Measure.prod_prod,ENNReal.toReal_mul,← measureReal_def,hu]
    rfl
  rw [he,Slots.avoid_probability ν (measurableSet_Iic.prod MeasurableSet.univ),hp,
    mul_comm t,neg_mul]

/-- Evaluate the conditional formula at the constant test one to identify
its multiplier, then apply it to the desired observable test. -/
theorem after_density (h : G.bounded B) (ha : G.active.Finite) (hν : G.ν univ < ⊤)
    {e : Event} (ht : e.1 ∈ Ico 0 1) (f : Test) (hf : Obs G (fun E => f (insert e E))) :
    onAfter G f e = ENNReal.ofReal ((1-e.1)^G.active.ncard * Real.exp (-(G.ν.real univ)*e.1)) *
      (∫⁻ w, f (insert e (advance e.1 '' offers G w)) ∂law (future G e.1)) := by
  have : IsFiniteMeasure G.ν := ⟨hν⟩
  have hν' : IsFiniteMeasure (future G e.1).ν :=
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν⟩
  have hc : ∀ i, IsProbabilityMeasure ((future G e.1).clocks i) := clocks_prob (G := G) h
  have hp : IsProbabilityMeasure (law (future G e.1)) := by unfold law; infer_instance
  obtain ⟨a,hs⟩ := after_formula h ha hν ht
  have he := hs (fun _ => 1) measurable_const
  rw [onAfter,setLIntegral_one,lintegral_one,measure_univ,mul_one,
    law,Measure.prod_prod,labels_mass h ha ht,batch_mass _ ht] at he
  rw [hs f hf,← he,ENNReal.ofReal_mul (pow_nonneg (sub_pos.mpr ht.2).le _),
    ENNReal.ofReal_pow (sub_pos.mpr ht.2).le]

/-- The empty draw has positive probability only in the absence of
active labels, and is then precisely the void event of the entire batch. -/
theorem empty_mass (h : G.bounded B) (_ha : G.active.Finite) (hν : G.ν univ < ⊤) :
    law G {w | offers G w = ∅} =
      if G.active = ∅ then ENNReal.ofReal (Real.exp (-(G.ν.real univ))) else 0 := by
  have := clocks_prob h
  have : IsFiniteMeasure G.ν := ⟨hν⟩
  by_cases ha : G.active = ∅
  · have he : {w | offers G w = ∅} = univ ×ˢ Slots.avoid univ := by
      ext w
      simp [offers,pointsOf,ha,Slots.avoid]
    have hu : (uniform.prod G.ν).real univ = G.ν.real univ := by
      rw [measureReal_def,← univ_prod_univ,Measure.prod_prod,measure_univ,one_mul]
      rfl
    rw [ite_eq_left ha,he,law,Measure.prod_prod,measure_univ,one_mul,
      Slots.avoid_probability G.ν MeasurableSet.univ,hu]
  · simp [offers,ha]

end Sharp.PS.Next
