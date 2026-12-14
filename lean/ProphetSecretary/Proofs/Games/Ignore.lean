module

public import ProphetSecretary.Proofs.Games.Superpose
public import ProphetSecretary.Proofs.Games.Restricted

/-! Ignore stream marks in a disjoint region. In particular zero marks
do not affect the benchmark, and adding them cannot lower the value. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical ENNReal Sharp.Cloud

namespace Sharp.Game

variable {G : Game} {ν : Law} {B : ℝ}

theorem integral_pull {Ω Δ : Type} [MeasurableSpace Ω] [MeasurableSpace Δ]
    {μ : Measure Ω} {ρ : Measure Δ} {f : Ω → Δ} (hf : MeasurePreserving f μ ρ)
    {g : Δ → ℝ} (hg : Measurable g) : (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ρ := by
  rw [← hf.map_eq,integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable]

theorem V_ignore (h : G.bounded B) (hf : ν univ < ⊤)
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) (hadd : (G.addStream ν).bounded B)
    {D : Set ℝ} (hd : MeasurableSet D)
    (hkeep : ∀ᵐ x ∂G.ν, x ∈ D) (homit : ∀ᵐ x ∂ν, x ∉ D) :
    G.V ≤ (G.addStream ν).V := by
  obtain ⟨μ,hm,ha,hb,he⟩ := superpose h hf hν hadd
  have := sample_prob h
  have : IsFiniteMeasure ν := ⟨hf⟩
  have hp := measurePreserving_fst.comp hb
  have hfilt : ∀ᵐ z ∂μ, {e ∈ (G.addStream ν).events (jointAdded z) | keepMark D e}
      = G.events (jointBase z).1 := by
    filter_upwards [he,hp.quasiMeasurePreserving.ae (stream_ae h hkeep),
      (measurePreserving_snd.comp hb).quasiMeasurePreserving.ae (cloud_ae homit)] with z hz hs ho
    rw [hz]
    ext e
    constructor
    · rintro ⟨h0|⟨p,hp,rfl⟩,hd'⟩
      · exact h0
      · exact (ho _ hp (hd'.resolve_left (not_not.mpr rfl))).elim
    · intro h'
      refine ⟨Or.inl h',?_⟩
      rcases h' with ⟨i,hi,rfl⟩|⟨p,hp,rfl⟩
      · exact Or.inl (Nat.succ_ne_zero _)
      · exact Or.inr (hs p hp)
  refine csSup_le ⟨_,wait,G.wait_legal,rfl⟩ ?_
  rintro _ ⟨r,hr,rfl⟩
  have hleg := legal_screen (G := G.addStream ν) (H := G) rfl hd hr
  refine le_trans (le_of_eq ?_) (value_le_V hadd hleg)
  unfold value
  refine (integral_pull ((MeasurePreserving.id uniform).prod hp)
    (G.measurable_score.comp hr.1)).symm.trans (Eq.trans ?_
    (integral_pull ((MeasurePreserving.id uniform).prod ha)
      ((G.addStream ν).measurable_score.comp hleg.1)))
  apply integral_congr_ae
  filter_upwards [(measurePreserving_snd (μ := uniform)).quasiMeasurePreserving.ae hfilt] with z hz
  change G.score (G.play r (z.1,(jointBase z.2).1)) =
    G.score ((G.addStream ν).play (screen D (earliest r)) (z.1,jointAdded z.2))
  rw [← play_earliest G r]
  unfold play
  rw [eligible_screen]
  rw [show {e ∈ (G.addStream ν).events (jointAdded z.2) | keepMark D e}
    = G.events (jointBase z.2).1 from hz]


theorem P_add_zero (h : G.bounded B) (hf : ν univ < ⊤)
    (hν : ∀ᵐ x ∂ν, x = 0) (hadd : (G.addStream ν).bounded B) :
    (G.addStream ν).P = G.P := by
  obtain ⟨μ,hm,ha,hb,he⟩ := superpose h hf (hν.mono fun _ hx => hx.ge) hadd
  have := sample_prob h
  have : IsFiniteMeasure ν := ⟨hf⟩
  have hp := measurePreserving_fst.comp hb
  refine congrArg (fun x => G.J + x)
    ((integral_pull ha (G.addStream ν).measurable_M).symm.trans
      (Eq.trans ?_ (integral_pull hp G.measurable_M)))
  apply integral_congr_ae
  filter_upwards [he,(measurePreserving_snd.comp hb).quasiMeasurePreserving.ae
    (cloud_ae hν)] with z hz h0
  have hi : insert (0:ℝ) (amount '' ((G.addStream ν).events (jointAdded z))) =
      insert (0:ℝ) (amount '' G.events (jointBase z).1) := by
    rw [hz,image_union]
    apply Set.Subset.antisymm
    · rintro x (rfl | hx | ⟨e,⟨p,hp,rfl⟩,rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr hx
      · exact Or.inl (h0 p hp)
    · exact insert_subset_insert (subset_union_left)
  exact congrArg sSup hi

end Sharp.Game

namespace Sharp.PS.Restricted

theorem ignore_zero {d B J : ℝ} {ν : Law} (hd : d ∈ Icc 0 B)
    (hν : ν univ < ⊤) (hb : ∀ᵐ y ∂ν, y ∈ Icc 0 B) (hJ : 0 ≤ J)
    (hpos : ∀ μ, positiveMarks μ B → C * (restricted d μ J).P ≤ (restricted d μ J).V) :
    C * (restricted d ν J).P ≤ (restricted d ν J).V := by
  let μ := ν.restrict (Ioi 0)
  let σ := ν.restrict (Ioi 0)ᶜ
  let H := restricted d μ J
  have hm : positiveMarks μ B := by
    refine ⟨(Measure.restrict_le_self _).trans_lt hν,?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae hb] with x hx hx'
    exact ⟨hx,hx'.2⟩
  have he : H.addStream σ = restricted d ν J := by
    simp only [H,restricted,Game.addStream,μ,σ,Measure.restrict_add_restrict_compl measurableSet_Ioi]
  have hz : ∀ᵐ y ∂σ, y = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi.compl,ae_restrict_of_ae hb] with x hx hx'
    exact le_antisymm (not_lt.mp hx) hx'.1
  have hσ : σ univ < ⊤ := (Measure.restrict_le_self _).trans_lt hν
  have h : H.bounded B := bounded hd hm.1 (ae_restrict_of_ae hb) hJ
  have hadd : (H.addStream σ).bounded B := he.symm ▸ bounded hd hν hb hJ
  rw [← he,Game.P_add_zero h hσ hz hadd]
  exact (hpos μ hm).trans (Game.V_ignore h hσ (hz.mono fun _ hh => hh.ge) hadd
    measurableSet_Ioi (hm.2.mono fun _ hx => hx.1) (hz.mono fun _ hh => not_lt.mpr hh.le))

end Sharp.PS.Restricted
