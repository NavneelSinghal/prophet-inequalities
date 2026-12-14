module

public import ProphetSecretary.Proofs.IID.BellmanMeckeSum

/-! Inserting a stream event at a fresh clock time does not affect the
earlier history. On finite batches with distinct clocks it is selected
precisely when the policy has not stopped earlier and accepts it. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.IID.Ranked
open Game Cloud

theorem batch_time_injective (ν : Law) [IsFiniteMeasure ν] :
    ∀ᵐ b ∂batchLaw ν, Function.Injective (fun i => (b.2 i).1) := by
  let ρ := uniform.prod (normalize ν)
  have hn : ∀ᵐ p ∂uniform.prod uniform, p.1 ≠ p.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
    filter_upwards with x
    change ∀ᵐ y ∂uniform, x ≠ y
    rw [ae_iff]; simp [uniform]
  have he (i j : ℕ) : ∀ᵐ b ∂batchLaw ν, (b.2 i).1 = (b.2 j).1 → i = j := by
    by_cases h : i = j
    · exact .of_forall fun _ _ => h
    have hp : MeasurePreserving Prod.fst ρ uniform := measurePreserving_fst
    have hh : MeasurePreserving (fun b : Batch => ((b.2 i).1,(b.2 j).1)) (batchLaw ν)
        (uniform.prod uniform) :=
      (hp.prod hp).comp ((pair_infinitePi (fun _ : ℕ => ρ) h).comp measurePreserving_snd)
    exact (hh.quasiMeasurePreserving.ae hn).mono fun _ hb h' => (hb h').elim
  exact ae_all_iff.mpr fun i => ae_all_iff.mpr (he i)

variable {I : Ranked} {s t u : ℝ} {q : Bool} {r : Policy} {C : ℝ → ℝ}

theorem scene_distinct (I : Ranked) (q : Bool) (t s : ℝ) :
    ∀ᵐ b ∂batchLaw (I.μ s), InjOn Prod.fst (I.scene q t b) := by
  filter_upwards [batch_time_injective (I.μ s),
    batch_time_ae (I.μ s) (show ∀ᵐ z ∂uniform, z ≠ t by rw [ae_iff]; simp [uniform])] with b hb ht
  intro e he a ha h
  rcases scene_mem he with rfl | ⟨i,_,rfl⟩ <;> rcases scene_mem ha with rfl | ⟨j,_,rfl⟩
  · rfl
  · exact (ht j h.symm).elim
  · exact (ht i h).elim
  · exact congrArg (fun k => ordinary (b.2 k)) (hb h)

theorem scene_finite (I : Ranked) (q : Bool) (t : ℝ) (b : Batch) :
    (I.scene q t b).Finite := by
  have hf : (pointsOf b).Finite := ((finite_Iio b.1).image b.2).image _
  unfold scene
  split
  · exact hf.insert _
  · exact hf

theorem scene_elapsed (ht : t ∈ Ioo (0:ℝ) 1) :
    ∀ᵐ b ∂batchLaw (I.μ s), elapsed (stop r u (I.scene q t b)) ∈ Icc (0:ℝ) 1 := by
  filter_upwards [batch_time_ae (I.μ s) (show ∀ᵐ z ∂uniform, z ∈ Ioc (0:ℝ) 1 from
    ae_restrict_mem measurableSet_Ioc)] with b hb
  refine ⟨le_min zero_le_one ?_,min_le_left _ _⟩
  by_cases h : stop r u (I.scene q t b) = expiry
  · rw [h]; norm_num [expiry]
  rcases scene_mem (stop_mem h) with he | ⟨i,_,he⟩
  · rw [he]; exact ht.1.le
  · rw [he]; exact (hb i).1.le

theorem stop_first {E : Set Event} (h : stop r u E ≠ expiry) :
    firstIn (eligible r u E) (stop r u E) := by
  unfold stop first at h ⊢
  split_ifs at h ⊢ with he
  · exact he.exists.choose_spec
  · contradiction

private theorem reach_iff {E : Set Event} (hf : E.Finite) (hi : InjOn Prod.fst E)
    {z : ℝ} (hz : z ≤ 1) :
    z ≤ elapsed (stop r u E) ↔ ∀ a ∈ eligible r u E, z ≤ a.1 := by
  by_cases hn : (eligible r u E).Nonempty
  · have hs : eligible r u E ⊆ E := fun _ h => h.1
    have ht := hf.subset hs
    obtain ⟨a,ha,hm⟩ := Finset.exists_min_image ht.toFinset Prod.fst
      (by simpa using hn)
    simp only [Set.Finite.mem_toFinset] at ha hm
    have he : stop r u E = a := PS.Slots.first_eq_of_inj (hi.mono hs) ⟨ha,hm⟩
    rw [he, elapsed, le_min_iff, and_iff_right hz]
    exact ⟨fun h a ha => h.trans (hm a ha),fun h => h a ha⟩
  · have he : eligible r u E = ∅ := not_nonempty_iff_eq_empty.mp hn
    simp [stop,first,firstIn,elapsed,he,expiry,hz]

private theorem earlier_iff {E : Set Event} {a e : Event} (h : a.1 < e.1) :
    a ∈ eligible r u (insert e E) ↔ a ∈ eligible r u E := by
  have hh : {b ∈ insert e E | b.1 < a.1} = {b ∈ E | b.1 < a.1} := by
    ext b
    change (b ∈ insert e E ∧ b.1 < a.1) ↔ b ∈ E ∧ b.1 < a.1
    rw [mem_insert_iff,or_and_right]
    simp only [or_iff_right (show ¬(b = e ∧ b.1 < a.1) by rintro ⟨rfl,h'⟩; exact h.not_gt h')]
  have hne : a ≠ e := fun he => h.ne (congrArg Prod.fst he)
  simp only [eligible,mem_ofPred_eq,hh]
  simp [hne]

theorem inserted_iff {E : Set Event} (hf : E.Finite) (hi : InjOn Prod.fst E)
    {e : Event} (hz : e.1 ≤ 1) (fresh : ∀ a ∈ E, a.1 ≠ e.1) :
    stop r u (insert e E) = e ↔
      e.1 ≤ elapsed (stop r u E) ∧ r u {b ∈ E | b.1 < e.1} e := by
  have hist : {b ∈ insert e E | b.1 < e.1} = {b ∈ E | b.1 < e.1} := by
    ext b
    by_cases hb : b = e <;> simp [hb]
  rw [reach_iff hf hi hz]
  constructor
  · intro h
    have hne : e ≠ expiry := by
      intro he; rw [he] at hz; norm_num [expiry] at hz
    have he := stop_first (show stop r u (insert e E) ≠ expiry by rwa [h])
    rw [h] at he
    refine ⟨fun a ha => le_of_not_gt fun h' => ?_,by rw [← hist]; exact he.1.2⟩
    exact h'.not_ge (he.2 a ((earlier_iff h').mpr ha))
  · rintro ⟨hh,ht⟩
    have hu : InjOn Prod.fst (insert e E) := by
      rintro a (rfl | ha) b (rfl | hb) he
      · rfl
      · exact (fresh b hb he.symm).elim
      · exact (fresh a ha he).elim
      · exact hi ha hb he
    apply PS.Slots.first_eq_of_inj (hu.mono (show eligible r u (insert e E) ⊆ _ from
      fun _ h => h.1))
    refine ⟨⟨mem_insert _ _, by rwa [hist]⟩, ?_⟩
    intro a ha
    exact le_of_not_gt fun h' => h'.not_ge (hh a ((earlier_iff h').mp ha))

end Sharp.IID.Ranked
