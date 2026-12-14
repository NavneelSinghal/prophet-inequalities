module

public import ProphetSecretary.Proofs.Games.NextPolicyScore

/-! Legal continuation policies for the finite-rate first-event argument.
The first observation is restored in its original label slot, or in one
extra stream batch. This reconstructs the observable event set on every
sample array. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Next
open Game

variable {G : Game} {B : ℝ} {e : Event} {r : Policy}

/-- A batch is nonempty with probability at most its intensity. -/
private lemma batch_bound (ν : Law) [IsFiniteMeasure ν] :
    batchLaw ν (Slots.avoid univ)ᶜ ≤ (uniform.prod ν) univ := by
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (batchLaw ν).real (Slots.avoid univ)ᶜ ≤ (uniform.prod ν).real univ
  rw [measureReal_compl (Slots.avoid_measurable MeasurableSet.univ),probReal_univ,
    measureReal_def,Slots.avoid_probability ν MeasurableSet.univ,ENNReal.toReal_ofReal (exp_pos _).le]
  linarith only [Real.add_one_le_exp (-(uniform.prod ν).real univ)]

/-- Finite total intensity implies only finitely many nonempty batches
almost surely. This includes the band consisting of zero marks. -/
theorem finite_events (h : G.bounded B) (hf : G.active.Finite) (hν : G.ν univ < ⊤) :
    ∀ᵐ w ∂G.sample, (G.events w).Finite := by
  have : IsFiniteMeasure G.ν := ⟨hν⟩
  let s := fun k : ℕ => (fun w : Sample => w.2 k) ⁻¹' (Slots.avoid univ)ᶜ
  have hs : ∑' k, G.sample (s k) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (b := ∑' k, (uniform.prod (G.ν.restrict (band k))) univ) ?_ ?_)
    · refine tsum_le_tsum fun k => ?_
      exact ((batch_marginal h k).measure_preimage
        (Slots.avoid_measurable MeasurableSet.univ).compl.nullMeasurableSet).le.trans
        (batch_bound _)
    · rw [Slots.regions_measure G.ν (fun _ => univ) (fun _ => MeasurableSet.univ)]
      exact measure_lt_top _ _
  filter_upwards [ae_finite_setOfPred_mem (s := s) hs] with w hw
  have ht : (stream w).Finite := by
    apply (hw.biUnion (fun k _ => (finite_Iio (w.2 k).1).image (w.2 k).2)).subset
    intro x hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    exact mem_iUnion₂.mpr ⟨k,fun hd => disjoint_left.mp hd hk (mem_univ x),hk⟩
  exact (hf.image _).union (ht.image _)

private def replay (e : Event) (w : Sample) : Sample :=
  (fun i => if i+1 = source e then (e.1,amount e) else later e.1 (w.1 i),
   fun k => match k with
    | 0 => (if source e = 0 then 1 else 0,fun _ => (e.1,amount e))
    | k+1 => ((w.2 k).1,fun j => later e.1 ((w.2 k).2 j)))

private lemma replay_meas (e : Event) : Measurable (replay e) := by
  unfold replay
  refine Measurable.prodMk (Measurable.of_eval fun i => ?_) (Measurable.of_eval fun k => ?_)
  · by_cases hi : i+1 = source e
    · simp only [ite_eq_left hi]; exact measurable_const
    · simp only [ite_eq_right hi,later]; fun_prop
  · cases k with
    | zero => exact measurable_const
    | succ k => simp only [later]; fun_prop

private lemma replay_events (he : source e ∈ G.indices) (w : Sample) :
    G.events (replay e w) = insert e (advance e.1 '' (rest G e).events w) := by
  ext a
  constructor
  · intro ha
    obtain ⟨t,ht,rfl⟩ := mem_events.mp ha
    rcases t with i | ⟨k,j⟩
    · by_cases hi : i+1 = source e
      · left; simp [readEvent,replay,hi,source,amount]
      · right
        refine ⟨_,mem_events.mpr ⟨.inl i,⟨⟨ht,hi⟩,mem_univ _⟩,rfl⟩,?_⟩
        simp only [readEvent,replay,ite_eq_right hi]; rfl
    · cases k with
      | zero =>
        change j < (if source e = 0 then 1 else 0) at ht
        split at ht
        next hs =>
          left
          change (e.1,0,amount e) = e
          rw [← hs]; rfl
        next => exact (Nat.not_lt_zero _ ht).elim
      | succ k =>
        exact Or.inr ⟨_,mem_events.mpr ⟨.inr (k,j),ht,rfl⟩,rfl⟩
  · rintro (heq | ⟨a,ha,rfl⟩)
    · subst a
      rcases he with hz | ⟨i,hi,hs⟩
      · refine mem_events.mpr ⟨.inr (0,0),?_,?_⟩
        · change 0 < (if source e = 0 then 1 else 0)
          simp [hz]
        · change (e.1,0,amount e) = e
          rw [← hz]; rfl
      · refine mem_events.mpr ⟨.inl i,hi,?_⟩
        change i+1 = source e at hs
        simp only [readEvent,replay,hs]
        rfl
    · obtain ⟨i,hi,rfl⟩ := mem_events.mp ha
      rcases i with i|⟨k,j⟩
      · refine mem_events.mpr ⟨.inl i,hi.1.1,?_⟩
        have hne : i+1 ≠ source e := hi.1.2
        simp only [readEvent,replay,ite_eq_right hne]; rfl
      · exact mem_events.mpr ⟨.inr (k+1,j),hi,rfl⟩

/-- The old policy is tested on the reconstructed array. The policy
itself only uses the transformed history visible up to the current time. -/
theorem legal_follows (h : G.bounded B) (hf : G.active.Finite) (hν : G.ν univ < ⊤)
    (he : source e ∈ G.indices) (ht : e.1 ∈ Ioo (0:ℝ) 1) (hr : G.Legal r) :
    (rest G e).Legal (follows e r) := by
  apply legal_of_decisions
  · intro a ha
    have hm : Measurable (advance e.1) := by unfold advance source amount; fun_prop
    have eq (z : ℝ × Sample) :
        a z.2 ∈ (rest G e).candidates (follows e r) z ↔
          a z.2 ∈ (rest G e).events z.2 ∧ 0 < (a z.2).1 ∧
          advance e.1 (a z.2) ∈ G.candidates r (z.1,replay e z.2) := by
      unfold candidates
      rw [mem_follows ht,replay_events he]
    simp_rw [eq]
    exact (measurable_snd ((rest G e).measurable_event ha)).inter
      ((measurableSet_lt measurable_const (ha.fst.comp measurable_snd)).inter
        (measurable_candidates_comp hr (measurable_fst.prodMk ((replay_meas e).comp measurable_snd))
          (hm.comp (ha.comp measurable_snd))))
  · have hb : (rest G e).bounded B := bounded_subset (bounded_without h _) _
      ⟨(sub_pos.mpr ht.2).le,sub_le_self _ ht.1.le⟩
    have hfa : (rest G e).active.Finite := hf.subset (fun _ hi => hi.1.1)
    have hν' : (rest G e).ν univ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν
    have := sample_prob hb
    have mp := (measurePreserving_snd (μ := uniform) (ν := (rest G e).sample)).quasiMeasurePreserving
    filter_upwards [mp.ae (finite_events hb hfa hν')] with z hz hn
    have he : ((rest G e).candidates (follows e r) z).Finite := hz.subset (fun _ h => h.1)
    obtain ⟨a,ha,hmin⟩ := exists_min_image _ Prod.fst he hn
    exact ⟨a,ha,hmin⟩

end Sharp.PS.Next
