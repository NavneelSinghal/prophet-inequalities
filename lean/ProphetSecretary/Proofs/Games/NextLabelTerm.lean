module

public import ProphetSecretary.Proofs.Games.NextSplit
public import ProphetSecretary.Proofs.Games.NextBatch

/-! The contribution of a specified label to the first-arrival decomposition.
We insert an independent clock and mark into the game without that label. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Sharp.Cloud
namespace Sharp.PS.Next
open Game

variable {G : Game} {B : ℝ} {f : Test}

/-- Every competing event comes from a label or an occupied slot of the batch. -/
private theorem before_iff (G : Game) (w : Draw) (t : ℝ) :
    (∀ a ∈ offers G w, t ≤ a.1) ↔
      (∀ j ∈ G.active, t ≤ (w.1 j).1) ∧ (∀ j < w.2.1, t ≤ (w.2.2 j).1) := by
  constructor
  · intro h
    exact ⟨fun j hj => h _ (.inl ⟨j,hj,rfl⟩),
      fun j hj => h _ (.inr ⟨_,⟨j,hj,rfl⟩,rfl⟩)⟩
  · rintro ⟨hl,hb⟩ _ (⟨j,hj,rfl⟩|⟨_,⟨j,hj,rfl⟩,rfl⟩)
    · exact hl j hj
    · exact hb j hj

theorem label_meas (hf : Obs G f) (i : ℕ) : Measurable (labelTerm G f i) := by
  refine Measurable.ite ?_ hf measurable_const
  simp_rw [before_iff]
  rw [measurableSet_setOfPred]
  have hi : Measurable (fun w : Draw => (point (i+1) (w.1 i)).1) := by
    unfold point
    fun_prop
  refine Measurable.and (Measurable.forall fun j => Measurable.forall fun _ => ?_)
    (Measurable.forall fun j => Measurable.imp ?_ ?_)
  · exact measurableSet_setOfPred.mp (measurableSet_le hi
      ((measurable_pi_apply j).comp measurable_fst).fst)
  · exact measurableSet_setOfPred.mp (measurableSet_lt measurable_const measurable_snd.fst)
  · exact measurableSet_setOfPred.mp (measurableSet_le hi
      ((measurable_pi_apply j).comp measurable_snd.snd).fst)

def putLabel (i : ℕ) (z : (ℝ × ℝ) × Draw) : Draw :=
  (Function.update z.2.1 i z.1,z.2.2)

/-- First erase the old mark of i and then overwrite both coordinates.
Erasing has no effect after the overwrite. -/
theorem putLabel_map (h : G.bounded B) (hν : G.ν univ < ⊤) {i : ℕ} (hi : i ∈ G.active) :
    MeasurePreserving (putLabel i)
      ((uniform.prod (G.law i)).prod (Next.law (G.without (i+1)))) (Next.law G) := by
  have := clocks_prob h
  have := clocks_prob (bounded_without h (i+1))
  have := (h.2.2.1 i hi).1.1
  have : IsFiniteMeasure G.ν := ⟨hν⟩
  have := law_prob h hν
  have := law_prob (bounded_without h (i+1)) hν
  let R := G.without (i+1)
  let erase (j : ℕ) (v : ℝ × ℝ) := if j = i then (v.1,0) else v
  have herase (j : ℕ) : MeasurePreserving (erase j) (G.clocks j) (R.clocks j) := by
    by_cases hj : j = i
    · subst j
      simp only [erase,clocks,R,without,hi,mem_ofPred_eq,ne_eq,not_true_eq_false,
        and_false,ite_false,ite_true]
      have h0 : MeasurePreserving (fun _ : ℝ => (0:ℝ)) (G.law i) (Measure.dirac 0) :=
        ⟨measurable_const, by rw [Measure.map_const,measure_univ,one_smul]⟩
      exact (MeasurePreserving.id uniform).prod h0
    · simp [R,clocks,without,erase,hj]
      exact MeasurePreserving.id _
  let E := fun w : Draw => ((fun j => erase j (w.1 j)),w.2)
  have he : MeasurePreserving E (Next.law G) (Next.law R) :=
    (Cut.mapFamily herase).prod (MeasurePreserving.id (batchLaw G.ν))
  have hp := (MeasurePreserving.id (uniform.prod (G.law i))).prod he
  let L := Measure.infinitePi G.clocks
  have hr := (update_family G.clocks i).comp (Slots.swap_mp (G.clocks i) L)
  rw [show G.clocks i = uniform.prod (G.law i) by simp [clocks,hi]] at hr
  have hm : MeasurePreserving (putLabel i)
      ((uniform.prod (G.law i)).prod (Next.law G)) (Next.law G) :=
    (hr.prod (MeasurePreserving.id (batchLaw G.ν))).comp
      ((measurePreserving_prodAssoc (uniform.prod (G.law i)) L (batchLaw G.ν)).symm _)
  have hid : putLabel i ∘ Prod.map id E = putLabel i := by
    funext z
    refine Prod.ext (funext fun j => ?_) rfl
    by_cases hj : j = i <;> simp [putLabel,E,erase,hj]
  refine ⟨hm.measurable,?_⟩
  change ((uniform.prod (G.law i)).prod (Next.law R)).map (putLabel i) = _
  rw [← hp.map_eq,Measure.map_map hm.measurable hp.measurable,hid,hm.map_eq]

theorem offers_putLabel {i : ℕ} (hi : i ∈ G.active) (p : ℝ × ℝ) (w : Draw) :
    offers G (putLabel i (p,w)) = insert (point (i+1) p) (offers (G.without (i+1)) w) := by
  ext e
  constructor
  · rintro (⟨j,hj,rfl⟩|he)
    · by_cases hji : j = i
      · subst j
        exact .inl (by simp [point,putLabel])
      · exact .inr (.inl ⟨j,⟨hj,Nat.succ_ne_succ_iff.mpr hji⟩,by simp [putLabel,hji]⟩)
    · exact .inr (.inr he)
  · rintro (rfl|⟨j,hj,rfl⟩|he)
    · exact .inl ⟨i,hi,by simp [point,putLabel]⟩
    · exact .inl ⟨j,hj.1,by simp [putLabel,show j ≠ i by simpa using hj.2]⟩
    · exact .inr he

/-- The independent clock has no atoms. Even including every unused
batch slot, there are only countably many possible ties. -/
theorem point_no_tie (G : Game) [IsProbabilityMeasure (Next.law G)]
    (μ : Law) [IsFiniteMeasure μ] :
    ∀ᵐ p ∂uniform.prod μ, ∀ᵐ w ∂Next.law G, ∀ a ∈ offers G w, p.1 ≠ a.1 := by
  have : NullSingletonClass uniform := by unfold uniform; infer_instance
  have single (u : Draw → ℝ) (hu : Measurable u) :
      ∀ᵐ p ∂uniform.prod μ, ∀ᵐ w ∂Next.law G, p.1 ≠ u w := by
    refine (Measure.ae_ae_comm (p:=fun (p : ℝ × ℝ) w => p.1 ≠ u w)
      (measurableSet_eq_fun measurable_fst.fst (hu.comp measurable_snd)).compl).mpr ?_
    exact .of_forall fun w => (Measure.quasiMeasurePreserving_fst (ν := μ)).ae
      (uniform.ae_ne (u w))
  have hl := ae_all_iff.mpr (fun j => single (fun w => (w.1 j).1) (by fun_prop))
  have hb := ae_all_iff.mpr (fun j => single (fun w => (w.2.2 j).1) (by fun_prop))
  filter_upwards [hl,hb] with p hp hq
  filter_upwards [ae_all_iff.mpr hp,ae_all_iff.mpr hq] with w hw hw'
  rintro _ (⟨j,_,rfl⟩|⟨_,⟨j,_,rfl⟩,rfl⟩)
  · exact hw j
  · exact hw' j

theorem firstTerm_insert (G : Game) (f : Test) (e : Event) (w : Draw)
    (ht : ∀ a ∈ offers G w, e.1 ≠ a.1) :
    firstTerm f (insert e (offers G w)) e =
      (afterLabels G e.1 ×ˢ afterBatch e.1).indicator
        (fun v => f (insert e (offers G v))) w := by
  have he : (∀ a ∈ insert e (offers G w), e.1 ≤ a.1) ↔
      w ∈ afterLabels G e.1 ×ˢ afterBatch e.1 := by
    constructor
    · intro h
      have strict (a) (ha : a ∈ offers G w) := (h a (.inr ha)).lt_of_ne (ht a ha)
      exact ⟨fun j hj => strict _ (.inl ⟨j,hj,rfl⟩), fun p hp => strict _ (.inr ⟨p,hp,rfl⟩)⟩
    · rintro ⟨hl,hb⟩ _ (rfl|⟨j,hj,rfl⟩|⟨p,hp,rfl⟩)
      · exact le_rfl
      · exact (hl j hj).le
      · exact (hb p hp).le
  simp only [firstTerm,he,Set.indicator]

theorem label_eq (h : G.bounded B) (hν : G.ν univ < ⊤) (hf : Obs G f)
    {i : ℕ} (hi : i ∈ G.active) :
    (∫⁻ w, labelTerm G f i w ∂Next.law G) = earliestPart G f (i+1) := by
  have := (h.2.2.1 i hi).1.1
  have := law_prob (bounded_without h (i+1)) hν
  have mp := putLabel_map h hν hi
  rw [← mp.lintegral_comp (label_meas hf i),lintegral_prod (fun z => labelTerm G f i (putLabel i z))
    ((label_meas hf i).comp mp.measurable).aemeasurable,earliestPart,marks]
  apply lintegral_congr_ae
  filter_upwards [point_no_tie (G.without (i+1)) (G.law i)] with p hp
  rw [onAfter,← lintegral_indicator ((afterLabels_meas _ _).prod (afterBatch_meas _))]
  apply lintegral_congr_ae
  filter_upwards [hp] with w hw
  rw [labelTerm,offers_putLabel hi,show (putLabel i (p,w)).1 i = p from Function.update_self ..]
  exact firstTerm_insert _ _ _ _ hw

end Sharp.PS.Next
