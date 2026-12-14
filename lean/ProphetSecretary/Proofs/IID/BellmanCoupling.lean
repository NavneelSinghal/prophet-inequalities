module

public import ProphetSecretary.Proofs.IID.BellmanData
public import ProphetSecretary.Proofs.Games.NextLaw

/-! A finite stream has a single-batch representation even when the marks
are unbounded. Match the joint avoidance probabilities across all bands. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter ProbabilityTheory
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Next
open Game Cloud Slots

variable {G : Game} [IsFiniteMeasure G.ν]

private theorem batch_coupling (hn : ∀ᵐ x ∂G.ν, 0 ≤ x) :
    ∃ ρ : Measure ((ℕ → Batch) × Batch), IsProbabilityMeasure ρ ∧
      MeasurePreserving Prod.fst ρ (ArrayLaw G) ∧ MeasurePreserving Prod.snd ρ (batchLaw G.ν) ∧
      ∀ᵐ w ∂ρ, (⋃ k, cloud (w.1 k)) = cloud w.2 := by
  have : ∀ k, IsProbabilityMeasure (G.batches k) := by
    intro k
    unfold batches
    infer_instance
  let byBand (b : Batch) (k : ℕ) := cloud b ∩ zone k
  have hc (b : Batch) : (cloud b).Finite := (finite_Iio b.1).image b.2
  have hh : ∃ ρ : Measure ((ℕ → Batch) × Batch), IsProbabilityMeasure ρ ∧
      MeasurePreserving Prod.fst ρ (ArrayLaw G) ∧ MeasurePreserving Prod.snd ρ (batchLaw G.ν) ∧
      ∀ᵐ w ∂ρ, original w.1 = byBand w.2 := by
    refine couple_bands original byBand (fun _ _ => hc _)
      (fun _ _ => (hc _).inter_of_left _) ?_ ?_ ?_
    · exact fun k _ hA => measurable_pi_apply (X:=fun _ : ℕ => Batch) k (avoid_measurable hA)
    · intro k U hU
      have he : {b | Disjoint (byBand b k) U} = avoid (U ∩ zone k) := by
        ext b
        simp only [byBand,avoid,mem_ofPred_eq,disjoint_iff_inter_eq_empty,inter_assoc,
          inter_comm (zone k)]
      rw [he]
      exact avoid_measurable (hU.inter (zone_measurable k))
    · intro A hA
      have he : miss byBand A = avoid (regions A) := by
        ext b
        simp only [miss,byBand,avoid,regions,mem_ofPred_eq,disjoint_iUnion_right]
        exact forall_congr' fun i => by
          rw [disjoint_iff_inter_eq_empty,disjoint_iff_inter_eq_empty,inter_assoc,inter_comm (zone i)]
      rw [he,miss_original,Measure.infinitePi_pi_univ _ (fun k => avoid_measurable (hA k))]
      exact avoid_regions G.ν A hA
  obtain ⟨ρ,hρ,hl,hr,he⟩ := hh
  refine ⟨ρ,hρ,hl,hr,?_⟩
  filter_upwards [he,hr.quasiMeasurePreserving.ae (cloud_ae hn)] with w hw hp
  change (⋃ k, original w.1 k) = cloud w.2
  rw [hw]
  ext p
  rw [mem_iUnion]
  constructor
  · rintro ⟨_,h⟩
    exact h.1
  · intro h
    have hm : p.2 ∈ ⋃ k, band k := by rw [band_cover]; exact hp p h
    obtain ⟨k,hk⟩ := mem_iUnion.mp hm
    exact ⟨k,h,trivial,hk⟩

theorem finite_law_coupling (hμ : ∀ i ∈ G.active, IsProbabilityMeasure (G.law i))
    (hn : ∀ᵐ x ∂G.ν, 0 ≤ x) :
    ∃ ρ : Measure (Sample × Draw), IsProbabilityMeasure ρ ∧
      MeasurePreserving Prod.fst ρ G.sample ∧ MeasurePreserving Prod.snd ρ (Next.law G) ∧
      ∀ᵐ w ∂ρ, G.events w.1 = offers G w.2 := by
  have : ∀ i, IsProbabilityMeasure (G.clocks i) := by
    intro i
    unfold clocks
    split_ifs with hi
    · have := hμ i hi
      infer_instance
    · infer_instance
  let L := Measure.infinitePi G.clocks
  have : IsProbabilityMeasure L := by unfold L; infer_instance
  obtain ⟨ρ,hρ,hl,hr,he⟩ := batch_coupling hn
  let pair (z : Labels × (ℕ → Batch) × Batch) : Sample × Draw := ((z.1,z.2.1),(z.1,z.2.2))
  have hp : MeasurePreserving (fun z => (pair z).1) (L.prod ρ) G.sample :=
    (MeasurePreserving.id L).prod hl
  have hq : MeasurePreserving (fun z => (pair z).2) (L.prod ρ) (Next.law G) :=
    (MeasurePreserving.id L).prod hr
  have hm : Measurable pair := hp.measurable.prodMk hq.measurable
  refine ⟨(L.prod ρ).map pair,(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance,
    ⟨measurable_fst,?_⟩,⟨measurable_snd,?_⟩,?_⟩
  · rw [Measure.map_map measurable_fst hm]
    exact hp.map_eq
  · rw [Measure.map_map measurable_snd hm]
    exact hq.map_eq
  · rw [ae_map_iff hm.aemeasurable (measurable_match G)]
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae he] with z hz
    change G.events (z.1,z.2.1) = offers G (z.1,z.2.2)
    have hs : stream (z.1,z.2.1) = cloud z.2.2 := hz
    rw [events,hs]
    rfl

end Sharp.PS.Next

namespace Sharp.IID.Ranked
open Game PS.Next

private theorem finite_meas (G : Game) : MeasurableSet {w | (G.events w).Finite} := by
  have he (w : Sample) : (G.events w).Finite ↔ ∃ s : Finset Ticket,
      ∀ i, G.visible w i → ∃ j ∈ s, readEvent w j = readEvent w i := by
    constructor
    · intro h
      choose f _ hf using fun e : G.events w => mem_events.mp e.property
      have := h.fintype
      refine ⟨(finite_range f).toFinset,fun i hi => ?_⟩
      let e : G.events w := ⟨readEvent w i,mem_events.mpr ⟨i,hi,rfl⟩⟩
      exact ⟨f e,(finite_range f).mem_toFinset.mpr ⟨e,rfl⟩,hf e⟩
    · rintro ⟨s,hs⟩
      refine (s.finite_toSet.image (readEvent w)).subset fun e he => ?_
      obtain ⟨i,hi,rfl⟩ := mem_events.mp he
      exact hs i hi
  simp_rw [he]
  rw [measurableSet_setOfPred]
  exact Measurable.exists fun s => Measurable.forall fun i =>
    (measurableSet_setOfPred.mp (G.measurable_visible i)).imp
      (Measurable.exists fun j => measurable_const.and
        (measurableSet_setOfPred.mp (measurableSet_eq_fun
          (measurable_readEvent j) (measurable_readEvent i))))

private theorem phase_coupling (I : Ranked) (q : Bool) (s : ℝ) :
    ∃ ρ : Measure (Sample × Draw), IsProbabilityMeasure ρ ∧
      MeasurePreserving Prod.fst ρ (I.phase q s).sample ∧
      MeasurePreserving Prod.snd ρ (PS.Next.law (I.phase q s)) ∧
      ∀ᵐ w ∂ρ, (I.phase q s).events w.1 = offers (I.phase q s) w.2 := by
  have : IsFiniteMeasure (I.phase q s).ν := I.finite_μ s
  apply finite_law_coupling _ (I.nn_μ s)
  intro i _
  exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac I.d))

theorem phase_finite (I : Ranked) (q : Bool) (s : ℝ) :
    ∀ᵐ w ∂(I.phase q s).sample, ((I.phase q s).events w).Finite := by
  obtain ⟨ρ,_,hl,_,he⟩ := phase_coupling I q s
  rw [← hl.map_eq,ae_map_iff hl.measurable.aemeasurable (finite_meas _)]
  filter_upwards [he] with w hw
  rw [hw]
  have ha : (I.phase q s).active.Finite :=
    (finite_singleton 0).inter_of_left _
  have hb : (cloud w.2.2).Finite := (finite_Iio w.2.2.1).image w.2.2.2
  exact (ha.image _).union (hb.image _)

private theorem offers_scene (I : Ranked) (q : Bool) (s : ℝ) (w : Draw)
    (hw : q = true → (w.1 0).2 = I.d) :
    offers (I.phase q s) w = I.scene q (w.1 0).1 w.2 := by
  cases q
  · simp [offers,phase,game,restricted,subset,scene]
  · simp [offers,phase,game,restricted,subset,scene,hw rfl]

theorem phase_meas (I : Ranked) (q : Bool) (s : ℝ) {r : Policy}
    (hr : (I.phase q s).Legal r) :
    Measurable (fun z : ℝ × (ℝ × Batch) => stop r z.1 (I.scene q z.2.1 z.2.2)) := by
  let view (z : ℝ × ℝ × Batch) : Draw := (fun _ => (z.2.1,I.d),z.2.2)
  have hv : Measurable view :=
    (Measurable.of_eval fun _ => measurable_snd.fst.prodMk measurable_const).prodMk measurable_snd.snd
  have he (z : ℝ × ℝ × Batch) : (I.phase q s).events (encode (view z)) =
      I.scene q z.2.1 z.2.2 :=
    (events_encode _ _).trans (offers_scene I q s (view z) (fun _ => rfl))
  simp_rw [← he]
  exact hr.1.comp (measurable_fst.prodMk (measurable_encode.comp hv))

private theorem phase_project (I : Ranked) (q : Bool) (s : ℝ) :
    MeasurePreserving (fun w : Draw => ((w.1 0).1,w.2)) (PS.Next.law (I.phase q s))
      (uniform.prod (batchLaw (I.μ s))) ∧
    ∀ᵐ w ∂PS.Next.law (I.phase q s), offers (I.phase q s) w = I.scene q (w.1 0).1 w.2 := by
  let G := I.phase q s
  have hc (i : ℕ) : G.clocks i = uniform.prod
      (Measure.dirac (if i ∈ G.active then I.d else 0)) := by
    unfold Game.clocks
    split_ifs <;> rfl
  have : ∀ i, IsProbabilityMeasure (G.clocks i) := by
    intro i
    rw [hc]
    infer_instance
  have := I.finite_μ s
  have hp := measurePreserving_eval_infinitePi G.clocks 0
  rw [hc] at hp
  refine ⟨(measurePreserving_fst.comp hp).prod (MeasurePreserving.id (batchLaw (I.μ s))),?_⟩
  have hm := (measurePreserving_snd.comp hp).comp
    (measurePreserving_fst (ν := batchLaw (I.μ s)))
  have hd (x : ℝ) : ∀ᵐ y ∂Measure.dirac x, y = x := by simp
  filter_upwards [hm.quasiMeasurePreserving.ae (hd _)] with w hw
  refine offers_scene I q s w fun hq => ?_
  have hi : 0 ∈ G.active := by simp [G,phase,game,restricted,subset,hq]
  exact hw.trans (ite_eq_left hi)

theorem phase_value (I : Ranked) (q : Bool) (s : ℝ) {r : Policy}
    (hr : (I.phase q s).Legal r) :
    (I.phase q s).value r =
      ∫ z : ℝ × (ℝ × Batch), amount (stop r z.1 (I.scene q z.2.1 z.2.2))
        ∂uniform.prod (uniform.prod (batchLaw (I.μ s))) := by
  obtain ⟨ρ,hρ,hl,hr',he⟩ := phase_coupling I q s
  obtain ⟨hp,ha⟩ := phase_project I q s
  have h₁ := (MeasurePreserving.id uniform).prod hl
  have h₂ := (MeasurePreserving.id uniform).prod (hp.comp hr')
  have hs (e : Event) : (I.phase q s).score e = amount e := by
    simp [score,phase,game,subset,restricted]
  unfold value
  simp_rw [hs]
  unfold amount
  rw [← h₁.map_eq,integral_map h₁.measurable.aemeasurable hr.1.snd.snd.aestronglyMeasurable,
    ← h₂.map_eq,integral_map h₂.measurable.aemeasurable (I.phase_meas q s hr).snd.snd.aestronglyMeasurable]
  refine integral_congr_ae ?_
  have hw : ∀ᵐ w ∂ρ, (I.phase q s).events w.1 = I.scene q (w.2.1 0).1 w.2.2 := by
    filter_upwards [he,hr'.quasiMeasurePreserving.ae ha] with w he' ha'
    exact he'.trans ha'
  filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hw] with z hz
  exact congrArg (fun E => amount (stop r z.1 E)) hz

end Sharp.IID.Ranked
