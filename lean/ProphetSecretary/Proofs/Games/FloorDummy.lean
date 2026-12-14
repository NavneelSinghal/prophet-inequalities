module

public import ProphetSecretary.Proofs.Games.FloorDummyValue
public import ProphetSecretary.Proofs.Games.TrialChange

/-! Supply a zero label for a finite set of active labels. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Floor
open Game

theorem dummy {G : Game} (h : G.CompactGame) (ha : G.active.Finite) :
    ∃ D : Game, D.CompactGame ∧ D.M =ᵐ[G.sample] G.M ∧ D.sample = G.sample ∧
      ∃ i ∈ D.active, D.α (i+1) = D.α 0 := by
  obtain ⟨i,hi⟩ := ha.exists_notMem
  let D : Game := {G with active := insert i G.active, law := Function.update G.law i (Measure.dirac 0)}
  have hd : i ∈ D.active := mem_insert _ _
  have hz : D.law i = Measure.dirac 0 := Function.update_self ..
  have hl (k : ℕ) (hk : k ∈ G.active) : D.law k = G.law k :=
    Function.update_of_ne (show k ≠ i by rintro rfl; exact hi hk) _ _
  have hs : D.sample = G.sample := by
    unfold sample
    congr 2
    funext k
    by_cases hk : k = i
    · subst k; simp [hd,hz,hi]
    · simp [D,hk]
  have hν : D.intensity = G.intensity := by
    have h0 : (Measure.dirac (0:ℝ)).restrict (Ioi 0) = 0 := by
      rw [Measure.restrict_eq_zero,Measure.dirac_apply,indicator_of_notMem self_notMem_Ioi]
    unfold intensity
    congr 2
    funext k
    by_cases hk : k = i
    · subst k; simp [hd,hz,hi,h0]
    · simp [D,hk]
  obtain ⟨he,hP,hV,hJ,hb,hr⟩ := h
  have hb' : D.bounded c := by
    refine ⟨hb.1,hb.2.1,?_,hb.2.2.2.1,hb.2.2.2.2.1,?_⟩
    · rintro k (rfl|hk)
      · rw [hz]
        exact ⟨⟨inferInstance,by simp,integrable_dirac (by simp)⟩,by simpa using hb.1⟩
      · rw [hl k hk]
        exact hb.2.2.1 k hk
    · rw [hν]
      exact hb.2.2.2.2.2
  have hM : D.M =ᵐ[G.sample] G.M := by
    have hm : ∀ᵐ w ∂D.sample, (w.1 i).2 = 0 := by
      apply (mark_marginal hb' i hd).quasiMeasurePreserving.ae (p := fun x => x = 0)
      simp [hz]
    rw [hs] at hm
    filter_upwards [hm] with w hw
    have hev : D.events w = insert ((w.1 i).1,i+1,0) (G.events w) := by
      simp only [events,D,image_insert_eq,hw,insert_union]
    rw [M,hev,M,maximum,maximum,image_insert_eq]
    simp [amount]
  have hP' : D.P = G.P := by
    rw [P,P,hs,integral_congr_ae hM]

  have hV' : D.V = G.V := by
    rw [Dummy.V_eq hb' he.1.2.1 he.2.1 hz]
    refine Trial.equivalent_V ?_ rfl rfl rfl hl
    ext k
    by_cases hk : k = i <;> simp [D,without,hk,hi]
  have hr' : D.rough := by
    unfold rough count
    rw [hν]
    exact hr
  refine ⟨D,?_,hM,hs,i,hd,Dummy.alpha hb' he.1.2.1 he.2.1 hd hz⟩
  exact ⟨⟨⟨⟨c,hb'⟩,he.1.2.1,he.1.2.2⟩,he.2.1,by rw [hV',hP',he.2.2]⟩,
    hP'.trans hP,hV'.trans hV,hJ,hb',hr'⟩

end Sharp.PS.Floor
