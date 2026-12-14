module

public import ProphetSecretary.Proofs.Games.Clip

/-! Sort clipped labels by a threshold for their tails. A simultaneous
permutation of the original labels preserves all Bellman values on
corresponding pending sets, including the caps used for clipping. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Compact

def score (μ : Law) := sSup {x : ℝ | 0 ≤ x ∧ x ≤ μ.real (Ioi x)}

theorem score_bound {μ : Law} [IsProbabilityMeasure μ] {x δ : ℝ} (hd : 0 < δ)
    (hx : δ ≤ x) (h : δ < μ.real (Ioi x)) : δ ≤ score μ := by
  refine le_csSup ⟨1,fun _ hy => hy.2.trans measureReal_le_one⟩ ?_
  exact ⟨hd.le,h.le.trans (measureReal_mono (Ioi_subset_Ioi hx))⟩

theorem score_tail {μ : Law} [IsProbabilityMeasure μ] {δ : ℝ}
    (_hd : 0 < δ) (h : δ < score μ) : δ ≤ μ.real (Ioi δ) := by
  have hn : {x : ℝ | 0 ≤ x ∧ x ≤ μ.real (Ioi x)}.Nonempty :=
    ⟨0,le_rfl,measureReal_nonneg⟩
  obtain ⟨x,⟨_,hx⟩,hdx⟩ := exists_lt_of_lt_csSup hn h
  exact (hdx.le.trans hx).trans (measureReal_mono (Ioi_subset_Ioi hdx.le))

variable {n : ℕ}

private theorem perm_bellman (X : Family n) (e : Order n) (S : Finset (Fin n)) :
    bellman (X ∘ e) S = bellman X (S.map e.toEmbedding) := by
  induction S using Finset.strongInductionOn
  case _ S ih =>
    rw [bellman.eq_1 (X ∘ e) S,bellman.eq_1 X (S.map e.toEmbedding),
      Finset.sum_coe_sort S (fun i => ∫ y, max y (bellman (X ∘ e) (S.erase i)) ∂(X ∘ e) i),
      Finset.sum_coe_sort (S.map e.toEmbedding)
        (fun i => ∫ y, max y (bellman X ((S.map e.toEmbedding).erase i)) ∂X i),
      Finset.sum_map,Finset.card_map]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ih _ (Finset.erase_ssubset hi),Finset.map_erase]
    rfl

private theorem perm_cap (X : Family n) (e : Order n) (i : Fin n) :
    Clip.cap (X ∘ e) i = Clip.cap X (e i) := by
  rw [Clip.cap,Clip.cap,perm_bellman,Finset.map_erase,Finset.map_univ_equiv]
  rfl

private theorem perm_prophet (X : Family n) (h : Valid X) (e : Order n) :
    prophet (X ∘ e) = prophet X := by
  have : ∀ i, IsProbabilityMeasure (X i) := fun i => (h.2.1 i).1
  let f := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e
  have he (x : Fin n → ℝ) : range (f x) = range x := by
    rw [← e.surjective.range_comp (f x)]
    exact congrArg range (funext fun i => MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Fin n => ℝ) e x i)
  unfold prophet
  rw [← (measurePreserving_piCongrLeft X e).integral_comp'
    (fun x => sSup (insert 0 (range x)))]
  exact integral_congr_ae (.of_forall fun x => congrArg (fun A => sSup (insert 0 A)) (he x).symm)

theorem sort {n : ℕ} (X : Family n) (h : Valid X) :
    ∃ Y : Family n, Valid Y ∧ prophet Y = prophet X ∧ secretary Y = secretary X ∧
      (clipped Y).J = (clipped X).J ∧ Antitone (fun i : Fin n => score ((clipped Y).law i)) := by
  let f (i : Fin n) := score ((clipped X).law i)
  let e := Tuple.sortDesc f
  have hp := perm_prophet X h e
  have ho : ∀ i, Offer ((X ∘ e) i) := fun i => h.2.1 (e i)
  refine ⟨X ∘ e,⟨h.1,ho,hp.symm ▸ h.2.2⟩,hp,?_,?_,?_⟩
  · rw [Finite.secretary_eq _ ho,Finite.secretary_eq _ h.2.1,perm_bellman,Finset.map_univ_equiv]
  · rw [Clip.running_eq,Clip.running_eq,← Equiv.sum_comp e (Clip.payment X)]
    exact Finset.sum_congr rfl fun i _ => by rw [Clip.payment,perm_cap]; rfl
  · have hl (i : Fin n) : (clipped (X ∘ e)).law i = (clipped X).law (e i) := by
      refine ((Clip.realizes (X ∘ e)).law i).trans (Eq.trans ?_ ((Clip.realizes X).law (e i)).symm)
      rw [Clip.offers,Clip.offers,perm_cap]
      rfl
    simp_rw [hl]
    exact Tuple.antitone_sortDesc f

end Sharp.PS.Compact
