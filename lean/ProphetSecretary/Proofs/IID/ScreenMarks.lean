module

public import ProphetSecretary.Proofs.IID.RestrictedValue
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal Sharp.Cloud

namespace Sharp.IID

namespace Restricted

open PS.Slots Game Cloud

/-- Cut the observed cloud in each band while retaining the same time coordinates. -/
def selected (D : Set ℝ) (w : ℕ → Batch) (k : ℕ) :=
  cloud (w k) ∩ (univ ×ˢ D)

theorem disjoint_selected (D : Set ℝ) (w : ℕ → Batch) (k : ℕ) (A : Set Point) :
    Disjoint (selected D w k) A ↔ w k ∈ avoid (A ∩ (univ ×ˢ D)) := by
  simp only [selected,avoid,mem_ofPred_eq,disjoint_iff_inter_eq_empty,
    inter_assoc,inter_comm (univ ×ˢ D)]

theorem couple_selected (d : ℝ) (ν : Law) [IsFiniteMeasure ν] {D : Set ℝ} (hd : MeasurableSet D) :
    ∃ ρ : Measure ((ℕ → Batch) × (ℕ → Batch)), IsProbabilityMeasure ρ ∧
      MeasurePreserving Prod.fst ρ (ArrayLaw (restricted d (ν.restrict D))) ∧
      MeasurePreserving Prod.snd ρ (ArrayLaw (restricted d ν)) ∧
      ∀ᵐ w ∂ρ, original w.1 = selected D w.2 := by
  have : StandardBorelSpace (ℕ → Batch) := StandardBorelSpace.pi_countable (α:=fun _ : ℕ => Batch)
  have ht : MeasurableSet ((univ : Set ℝ) ×ˢ D) := MeasurableSet.univ.prod hd
  refine couple_bands original (selected D) ?_ ?_ ?_ ?_ ?_
  · exact fun w k => (finite_Iio (w k).1).image (w k).2
  · exact fun w k => ((finite_Iio (w k).1).image (w k).2).subset inter_subset_left
  · exact fun k _ hA => measurable_pi_apply (X:=fun _ : ℕ => Batch) k
      (avoid_measurable hA)
  · intro k U hU
    simp_rw [disjoint_selected]
    exact measurable_pi_apply (X:=fun _ : ℕ => Batch) k (avoid_measurable (hU.inter ht))
  · intro A hA
    have he : miss (selected D) A = univ.pi (fun k => avoid (A k ∩ (univ ×ˢ D))) := by
      ext w
      simp [miss,Set.mem_pi,disjoint_selected]
    rw [miss_original,he,Measure.infinitePi_pi_univ _ (fun k => avoid_measurable (hA k)),
      Measure.infinitePi_pi_univ _ (fun k => avoid_measurable ((hA k).inter ht))]
    refine tprod_congr fun k => ?_
    change batchLaw ((ν.restrict D).restrict (band k)) (avoid (A k)) =
      batchLaw (ν.restrict (band k)) (avoid (A k ∩ (univ ×ˢ D)))
    rw [avoid_probability _ (hA k),avoid_probability _ ((hA k).inter ht),
      measureReal_def, measureReal_def, ← Measure.restrict_apply (hA k),
      ← Measure.prod_restrict,Measure.restrict_univ, Measure.restrict_comm hd]

theorem selected_events (d : ℝ) (ν : Law) (D : Set ℝ)
    (u : ℕ → ℝ × ℝ) (w b : ℕ → Batch) (h : original w = selected D b) :
    (restricted d (ν.restrict D)).events (u,w) =
      {e ∈ (restricted d ν).events (u,b) | keepMark D e} := by
  have he (p : Point) : p ∈ stream (u,w) ↔ p ∈ stream (u,b) ∧ p.2 ∈ D := by
    change p ∈ ⋃ k, original w k ↔ _
    rw [h]
    simp [selected,stream,← exists_and_right]
  ext e
  constructor
  · rintro (⟨i,hi,rfl⟩|⟨p,hp,rfl⟩)
    · exact ⟨Or.inl ⟨i,hi,rfl⟩,Or.inl (Nat.succ_ne_zero _)⟩
    · exact ⟨Or.inr ⟨_,((he p).mp hp).1,rfl⟩,Or.inr ((he p).mp hp).2⟩
  · rintro ⟨⟨i,hi,rfl⟩|⟨p,hp,rfl⟩,hd⟩
    · exact Or.inl ⟨_,hi,rfl⟩
    · exact Or.inr ⟨_,(he p).mpr ⟨hp,hd.resolve_left (not_not.mpr rfl)⟩,rfl⟩

/-- Simulate any policy for the restricted marks by ignoring the other marks. -/
theorem screen_value (d : ℝ) (ν : Law) [IsFiniteMeasure ν] {D : Set ℝ} (hd : MeasurableSet D)
    {r : Policy} (hr : (restricted d (ν.restrict D)).Legal r) :
    (restricted d (ν.restrict D)).value r = (restricted d ν).value (screen D (earliest r)) := by
  let G := restricted d ν
  let F := restricted d (ν.restrict D)
  obtain ⟨ρ,hρ,hf,hg,he⟩ := couple_selected d ν hd
  let L := Measure.infinitePi G.clocks
  have hleft := (MeasurePreserving.id uniform).prod ((MeasurePreserving.id L).prod hf)
  have hright := (MeasurePreserving.id uniform).prod ((MeasurePreserving.id L).prod hg)
  have hleg := legal_screen (G := G) (H := F) rfl hd hr
  refine (Game.integral_pull hleft (F.measurable_score.comp hr.1)).symm.trans (Eq.trans ?_
    (Game.integral_pull hright (G.measurable_score.comp hleg.1)))
  apply integral_congr_ae
  filter_upwards [(measurePreserving_snd (μ := uniform)).quasiMeasurePreserving.ae
    ((measurePreserving_snd (μ := L)).quasiMeasurePreserving.ae he)] with z hz
  change F.score (F.play r (z.1,z.2.1,z.2.2.1)) =
    G.score (G.play (screen D (earliest r)) (z.1,z.2.1,z.2.2.2))
  rw [← play_earliest F r]
  unfold Game.play
  rw [eligible_screen,selected_events d ν D _ _ _ hz]
  rfl

end Restricted

theorem reduce_V {d : ℝ} {ν : Law} (h : poissonInput d ν) :
    (restricted d (ν.restrict (Ioi d))).V ≤ (restricted d ν).V := by
  let : IsFiniteMeasure ν := ⟨h.2.2.1⟩
  let F := restricted d (ν.restrict (Ioi d))
  refine csSup_le ⟨_,Game.wait,F.wait_legal,rfl⟩ ?_
  rintro _ ⟨r,hr,rfl⟩
  rw [Restricted.screen_value _ _ measurableSet_Ioi hr]
  exact Restricted.value_le_V h (Game.legal_screen (G := restricted d ν) (H := F) rfl measurableSet_Ioi hr)

end Sharp.IID
