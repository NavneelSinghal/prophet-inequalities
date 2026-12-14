module

public import ProphetSecretary.Proofs.Games.SmallData
public import ProphetSecretary.Proofs.Games.TrialChange

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Small
open Game
variable {G : Game} {B x b u : ℝ} {F : Game} {j : ℕ} {μ : Law}

open Cut
variable {m : ℕ}

theorem rounded_eq {ν : Law} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (he : μ.restrict (Ioi b) = ν.restrict (Ioi b)) (hb : b ≤ cutoff m) :
    μ.map (rnd m) = ν.map (rnd m) := by
  have ht (s : Set ℝ) (hs : MeasurableSet s) (h0 : (0:ℝ) ∉ s) :
      μ.map (rnd m) s = ν.map (rnd m) s := by
    have hu : rnd m ⁻¹' s ⊆ Ioi b := by
      intro x hx
      by_contra hn
      have hh : ¬cutoff m < x := fun ht => hn (hb.trans_lt ht)
      exact h0 (by simpa only [mem_preimage,rnd,ite_eq_right hh] using hx)
    rw [Measure.map_apply (rnd_meas _) hs,Measure.map_apply (rnd_meas _) hs]
    simpa only [Measure.restrict_apply ((rnd_meas m) hs),inter_eq_left.mpr hu] using
      congrArg (fun ρ : Law => ρ (rnd m ⁻¹' s)) he
  have : IsProbabilityMeasure (μ.map (rnd m)) :=
    (Measure.isProbabilityMeasure_map_iff (rnd_meas m).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map (rnd m)) :=
    (Measure.isProbabilityMeasure_map_iff (rnd_meas m).aemeasurable).mpr inferInstance
  ext s hs
  by_cases h0 : (0:ℝ) ∈ s
  · rw [← compl_compl s,prob_compl_eq_one_sub hs.compl,prob_compl_eq_one_sub hs.compl,
      ht _ hs.compl (by simpa)]
  · exact ht s hs h0

theorem same_law (h : G.Enlarged) (hf : G.lowChange b u F) (hb : b ≤ cutoff m)
    (i : ℕ) (hi : i ∈ (cut G m).active) :
    (cut F m).law i = (cut G m).law i := by
  obtain ⟨B,hG⟩ := h.1
  obtain ⟨C,hF⟩ := hf.1.1
  have := (hG.2.2.1 i hi.1).1.1
  have := (hF.2.2.1 i (hf.2.1.symm ▸ hi.1)).1.1
  exact rounded_eq (hf.2.2.2.1 i hi.1) hb

theorem same_stream (hf : G.lowChange b u F) (hb : b ≤ cutoff m) :
    (cut F m).ν = (cut G m).ν := by
  have hh := Ioi_subset_Ioi hb
  change F.ν.restrict (Ioi (cutoff m)) = G.ν.restrict (Ioi (cutoff m))
  rw [← Measure.restrict_restrict_of_subset (μ:=F.ν) hh,hf.2.2.2.2.2.1,
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hb)]

theorem same_active (hf : G.lowChange b u F) (m : ℕ) :
    (cut F m).active = (cut G m).active := by simp [cut,hf.2.1]

theorem same_sample (h : G.Enlarged) (hf : G.lowChange b u F) (hb : b ≤ cutoff m) :
    (cut F m).sample = (cut G m).sample := by
  unfold sample
  rw [same_active hf,same_stream hf hb]
  congr 2
  funext i
  by_cases hi : i ∈ (cut G m).active
  · simp [hi,same_law h hf hb i hi]
  · simp [hi]

theorem same_value (h : G.Enlarged) (hf : G.lowChange b u F) (hb : b ≤ cutoff m)
    (S : Set ℕ) (s : ℝ) : (cut F m).v S s = (cut G m).v S s := by
  refine Trial.equivalent_V (by simp [Game.subset,same_active hf])
    (by simp [Game.subset,cut,hf.2.2.1]) (hf.1.2.1.trans h.2.1.symm)
    (by simp [Game.subset,same_stream hf hb]) (fun i hi => same_law h hf hb i hi.1)

end Sharp.PS.Small
