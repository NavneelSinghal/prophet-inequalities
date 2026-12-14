module

public import ProphetSecretary.Proofs.Games.SlotsSingle

@[expose] public section
noncomputable section
open MeasureTheory Set Real ProbabilityTheory Filter
open scoped ENNReal NNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Slots
open Cloud Game

theorem events_subset_measurable {Ω : Type} [MeasurableSpace Ω] (G : Game)
    {f g : Ω → Sample} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {w | G.events (f w) ⊆ G.events (g w)} := by
  have he (w : Ω) : G.events (f w) ⊆ G.events (g w) ↔
      ∀ i, G.visible (f w) i → ∃ j, G.visible (g w) j ∧
        readEvent (g w) j = readEvent (f w) i := by
    refine ⟨fun h i hi => mem_events.mp (h (mem_events.mpr ⟨i,hi,rfl⟩)),?_⟩
    intro h e he
    obtain ⟨i,hi,rfl⟩ := mem_events.mp he
    exact mem_events.mpr (h i hi)
  simp_rw [he]
  rw [measurableSet_setOfPred]
  exact Measurable.forall fun i => (measurableSet_setOfPred.mp (hf (G.measurable_visible i))).imp
    (Measurable.exists fun j => (measurableSet_setOfPred.mp (hg (G.measurable_visible j))).and
      (measurableSet_setOfPred.mp (measurableSet_eq_fun
        ((measurable_readEvent j).comp hg) ((measurable_readEvent i).comp hf))))

theorem projection_coupling_of {G : Game} {ν σ : Law} {m N : ℕ} {p : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g : Ω → Sample} (hf : MeasurePreserving f μ (G.addStream σ).sample)
    (hg : MeasurePreserving g μ (G.slots m N ν).sample)
    {D : Set Ω} (_hD : MeasurableSet D) (hp : μ.real D ≤ p)
    (he : ∀ᵐ w ∂μ, w ∉ D → (G.addStream σ).events (f w) =
      projectSet N ((G.slots m N ν).events (g w))) :
    projection_coupling (G.addStream σ) (G.slots m N ν) N p := by
  let S := G.addStream σ
  let L := G.slots m N ν
  let R (w : Ω) := (f w,g w)
  let A := {z : Sample × Sample | S.events z.1 ≠ projectSet N (L.events z.2)}
  have hm : Measurable R := hf.measurable.prodMk hg.measurable
  have ha : MeasurableSet A := by
    simp only [A, S, L, ne_eq,project_events G ν σ,Set.Subset.antisymm_iff]
    exact ((events_subset_measurable S measurable_fst
      ((measurable_projectSample N).comp measurable_snd)).inter
        (events_subset_measurable S ((measurable_projectSample N).comp measurable_snd)
          measurable_fst)).compl
  refine ⟨μ.map R,(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance,
    ⟨measurable_fst,?_⟩,⟨measurable_snd,?_⟩,A,ha,?_,.of_forall fun _ h => not_not.mp h⟩
  · rw [Measure.map_map measurable_fst hm]
    exact hf.map_eq
  · rw [Measure.map_map measurable_snd hm]
    exact hg.map_eq
  · rw [measureReal_def,Measure.map_apply hm ha]
    refine le_trans ?_ hp
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [he] with w hw
    exact fun h => of_not_not fun h' => h (hw h')

abbrev Z := Tape × (ℕ → Batch) × (ℕ → Batch) × Batch
def streamSample (z : Z) : Sample := (z.1,z.2.1)
def slotSample (z : Z) : Sample := (prepend (slotPoint z.2.2.2,z.1),z.2.2.1)

theorem prepend_slot {G : Game} {ν : Law} {B : ℝ} {m : ℕ}
    (h : G.bounded B) (hν : positiveMarks ν B) (hm : 1 ≤ m) :
    MeasurePreserving prepend
      ((uniform.prod (maxLaw ((m : ℝ≥0∞)⁻¹ • ν))).prod (Measure.infinitePi G.clocks))
      (Measure.infinitePi (G.slots m 1 ν).clocks) := by
  let L := G.slots m 1 ν
  have := clocks_prob (bounded_slots h hν hm 1)
  have he : L.clocks 0 = uniform.prod (maxLaw ((m : ℝ≥0∞)⁻¹ • ν)) := by
    simp [L,clocks,slots]
  have hs : (fun i => L.clocks (i+1)) = G.clocks := by
    funext i
    rw [add_comm]
    simp only [L,clocks,slots_active,slots_law]
  have hp := prepend_mp L.clocks
  rw [hs,he] at hp
  exact hp

theorem slotSample_mp {G : Game} {ν : Law} {B : ℝ} {m : ℕ}
    (h : G.bounded B) (hν : positiveMarks ν B) (hm : 1 ≤ m)
    {ρ : Measure ((ℕ → Batch) × (ℕ → Batch) × Batch)} [IsProbabilityMeasure ρ]
    (hp : MeasurePreserving Prod.snd ρ
      ((ArrayLaw G).prod (batchLaw ((m : ℝ≥0∞)⁻¹ • ν)))) :
    MeasurePreserving slotSample ((Measure.infinitePi G.clocks).prod ρ)
      (G.slots m 1 ν).sample := by
  have : IsFiniteMeasure ν := ⟨hν.1⟩
  have := inv_finite ν hm
  have := clocks_prob h
  have := batches_prob h
  let C := Measure.infinitePi G.clocks
  let M := (m : ℝ≥0∞)⁻¹ • ν
  let A := ArrayLaw G
  let Q := batchLaw M
  have h1 := (MeasurePreserving.id C).prod ((swap_mp A Q).comp hp)
  have h2 := (split_mp C Q A).comp h1
  have h3 := (((slotPoint_mp M).prod (MeasurePreserving.id C)).comp (swap_mp C Q)).prod
    (MeasurePreserving.id A)
  exact ((prepend_slot h hν hm).prod (MeasurePreserving.id A)).comp (h3.comp h2)

theorem first_positive_ae {ν : Law} {B : ℝ} (hν : positiveMarks ν B) :
    ∀ᵐ b ∂batchLaw ν, b.1 = 0 ∨ 0 < (b.2 0).2 := by
  have : IsFiniteMeasure ν := ⟨hν.1⟩
  by_cases hn : ν univ = 0
  · have hm : ∀ᵐ n ∂poissonMeasure (ν univ).toNNReal, n = 0 := by
      rw [ae_iff]
      change poissonMeasure (ν univ).toNNReal ({0} : Set ℕ)ᶜ = 0
      rw [prob_compl_eq_zero_iff (measurableSet_singleton _), poissonMeasure_singleton]
      simp [hn]
    exact (measurePreserving_fst.quasiMeasurePreserving.ae hm).mono fun _ he => Or.inl he
  · have hm : ∀ᵐ x ∂normalize ν, 0 < x := by
      rw [normalize,ite_eq_right hn]
      exact Measure.ae_smul_measure (hν.2.mono fun _ hx => hx.1) _
    have hp : MeasurePreserving (fun b : Batch => (b.2 0).2) (batchLaw ν) (normalize ν) :=
      measurePreserving_snd.comp ((measurePreserving_eval_infinitePi
        (fun _ : ℕ => uniform.prod (normalize ν)) 0).comp measurePreserving_snd)
    exact (hp.quasiMeasurePreserving.ae hm).mono fun _ he => Or.inr he

theorem single_slotPoint {b : Batch} (hn : b.1 < 2) (hp : b.1 = 0 ∨ 0 < (b.2 0).2) :
    cloud (single (slotPoint b)) = cloud b := by
  by_cases hz : b.1 = 0
  · have hmax : batchMax b = 0 := by simp [batchMax,cloud,hz]
    ext p
    rw [mem_cloud_single]
    simp [slotPoint,hmax,cloud,hz]
  have hpos := hp.resolve_left hz
  have he : b.1 = 1 := by omega
  have hc : cloud b = {b.2 0} := by
    ext p
    simp [cloud,he]
  have hm : batchMax b = (b.2 0).2 := by
    unfold batchMax
    rw [hc]
    simp [max_eq_right hpos.le]
  ext p
  rw [mem_cloud_single,hc]
  simp [slotPoint,hm,hpos,eq_comm]

theorem stream_project_slot (z : Z) :
    stream (projectSample 1 (slotSample z)) =
      cloud (single (slotPoint z.2.2.2)) ∪ ⋃ k, cloud (z.2.2.1 k) := by
  ext p
  rw [stream,mem_iUnion,mem_union,mem_iUnion]
  constructor
  · rintro ⟨(_|k),hk⟩
    · exact Or.inl hk
    · exact Or.inr ⟨k,by simpa [projectSample,slotSample] using hk⟩
  · rintro (h|⟨k,h⟩)
    · exact ⟨0,h⟩
    · exact ⟨k+1,by simpa [projectSample,slotSample] using h⟩

theorem events_agree {G : Game} {ν σ : Law} {m : ℕ} (z : Z)
    (he : original z.2.1 = combined z.2.2) (hn : z.2.2.2.1 < 2)
    (hp : z.2.2.2.1 = 0 ∨ 0 < (z.2.2.2.2 0).2) :
    (G.addStream σ).events (streamSample z) =
      projectSet 1 ((G.slots m 1 ν).events (slotSample z)) := by
  have hc := single_slotPoint hn hp
  have hpos (p : Point) (h : p ∈ cloud z.2.2.2) : 0 < p.2 := by
    rw [← hc] at h
    obtain ⟨hp',rfl⟩ := (mem_cloud_single _ _).mp h
    exact hp'
  have hs : stream (streamSample z) = stream (projectSample 1 (slotSample z)) := by
    rw [stream_project_slot, hc]
    change (⋃ k, original z.2.1 k) = _
    rw [he]
    ext p
    simp only [combined,mem_iUnion,mem_union,mem_inter_iff]
    constructor
    · rintro ⟨k,h|⟨h,_⟩⟩
      · exact Or.inr ⟨k,h⟩
      · exact Or.inl h
    · rintro (h|⟨k,h⟩)
      · obtain ⟨k,hk⟩ := mem_iUnion.mp (show p.2 ∈ ⋃ i, band i by
          rw [band_cover]; exact (hpos p h).le)
        exact ⟨k,Or.inr ⟨h,trivial,hk⟩⟩
      · exact ⟨k,Or.inl h⟩
  rw [project_events G ν σ,events,events,hs]
  have hl : (projectSample 1 (slotSample z)).1 = (streamSample z).1 := by
    funext j
    simp only [projectSample,slotSample,streamSample, Nat.add_comm 1 j,prepend]
  rw [hl]

theorem one_slot_coupling {G : Game} {ν : Law} {B : ℝ} {m : ℕ}
    (h : G.bounded B) (hν : positiveMarks ν B) (hm : 1 ≤ m) :
    projection_coupling (G.addStream ((m : ℝ≥0∞)⁻¹ • ν)) (G.slots m 1 ν) 1
      ((ν.real univ / m)^2/2) := by
  let M := (m : ℝ≥0∞)⁻¹ • ν
  let C := Measure.infinitePi G.clocks
  have hM : positiveMarks M B :=
    hν.smul (ENNReal.inv_lt_top.mpr (by positivity))
  have : IsFiniteMeasure M := ⟨hM.1⟩
  have := clocks_prob h
  have := batches_prob h
  have := batches_prob (bounded_addStream h hM)
  obtain ⟨ρ,hρ,ha,hb,he⟩ := superpose_arrays h hM
  have hf : MeasurePreserving streamSample (C.prod ρ) (G.addStream M).sample :=
    (MeasurePreserving.id C).prod ha
  have hg := slotSample_mp h hν hm hb
  have hz : MeasurePreserving Prod.snd (C.prod ρ) ρ := measurePreserving_snd
  have hp : MeasurePreserving (fun z : Z => z.2.2.2) (C.prod ρ) (batchLaw M) :=
    measurePreserving_snd.comp (hb.comp hz)
  have hn : MeasurePreserving (fun z : Z => z.2.2.2.1) (C.prod ρ)
      (poissonMeasure (M univ).toNNReal) := measurePreserving_fst.comp hp
  refine projection_coupling_of hf hg (hn.measurable (measurableSet_Ici (a:=2))) ?_ ?_
  · rw [measureReal_def,hn.measure_preimage measurableSet_Ici.nullMeasurableSet]
    refine (poisson_collision (M univ).toNNReal).trans_eq ?_
    simp only [ENNReal.coe_toNNReal_eq_toReal, M,smul_apply,smul_eq_mul,measureReal_def,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,div_eq_mul_inv]
    rw [mul_comm (m:ℝ)⁻¹]
  · filter_upwards [hz.quasiMeasurePreserving.ae he,
      hp.quasiMeasurePreserving.ae (first_positive_ae hM)] with z hz' hp' hbad
    exact events_agree z hz' (lt_of_not_ge hbad) hp'

end Sharp.PS.Slots
