module

public import ProphetSecretary.Proofs.Games.CutRestoreBase

/-! Restoring the original independent sample from the rounded game,
ps/at.tex lines 220–239. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Sharp.Cloud
namespace Sharp.PS.Cut
open Game

variable {G : Game} {B : ℝ}

theorem noise_inactive (h : G.bounded B) (m : ℕ) :
    ∀ᵐ w ∂noise G m, ∀ i < m, i ∉ G.active → (w.1 i).2 = 0 := by
  have := noiseClock_prob h m
  have := batches_prob h
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun hi => ae_all_iff.mpr fun ha => ?_
  have mp := (measurePreserving_eval_infinitePi (noiseClock G m) i).comp
    (measurePreserving_fst (ν := Measure.infinitePi G.batches))
  rw [noiseClock,ite_eq_left hi,labelLaw,ite_eq_right ha] at mp
  have := smallLaw_prob (Measure.dirac 0) m
  exact (measurePreserving_snd.comp mp).quasiMeasurePreserving.ae
    (p := fun y => y = 0) (normalized_ae (ae_restrict_of_ae (by simp)) rfl)

private theorem normalize_mass (ν : Law) [IsFiniteMeasure ν] :
    ν univ • normalize ν = ν := by
  by_cases hn : ν univ = 0
  · rw [hn,zero_smul,Measure.measure_univ_eq_zero.mp hn]
  · rw [normalize,ite_eq_right hn,smul_smul,ENNReal.mul_inv_cancel hn (measure_ne_top ν _),one_smul]

/-- On the lower part of the law, the replacement has the normalized
restricted law and the branch probability supplies its total mass. -/
theorem unround_map (μ : Law) [IsProbabilityMeasure μ] (m : ℕ) :
    MeasurePreserving (fun p : ℝ × ℝ => unround m p.1 p.2)
      ((μ.map (rnd m)).prod (smallLaw μ m)) μ := by
  have := smallLaw_prob μ m
  let f := fun p : ℝ × ℝ => unround m (rnd m p.1) p.2
  have hf : Measurable f := (unround_meas m).comp ((rnd_meas m).prodMap measurable_id)
  let A := Iic (cutoff m)
  have hlo : ((μ.restrict A).prod (smallLaw μ m)).map f = μ.restrict A := by
    have he : f =ᵐ[(μ.restrict A).prod (smallLaw μ m)] Prod.snd := by
      filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae
        (ae_restrict_mem (μ := μ) (measurableSet_Iic (a := cutoff m)))] with p hp
      have hh : p.1 ≤ cutoff m := hp
      simp [f,rnd,unround,hh.not_gt]
    rw [Measure.map_congr he,Measure.map_snd_prod]
    exact normalize_mass _
  have hhi : ((μ.restrict Aᶜ).prod (smallLaw μ m)).map f = μ.restrict Aᶜ := by
    have he : f =ᵐ[(μ.restrict Aᶜ).prod (smallLaw μ m)] Prod.fst := by
      filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae
        (ae_restrict_mem (μ := μ) (measurableSet_Iic (a := cutoff m)).compl)] with p hp
      have hh : cutoff m < p.1 := lt_of_not_ge hp
      simp [f,rnd,unround,hh,((cutoff_pos m).trans hh).ne']
    rw [Measure.map_congr he,Measure.map_fst_prod,measure_univ,one_smul]
  have mp : MeasurePreserving (rnd m) μ (μ.map (rnd m)) := ⟨rnd_meas m,rfl⟩
  have hp := mp.prod (MeasurePreserving.id (smallLaw μ m))
  refine ⟨unround_meas m,?_⟩
  rw [← hp.map_eq,Measure.map_map (unround_meas m) hp.measurable]
  change (μ.prod (smallLaw μ m)).map f = μ
  have hsplit : μ.prod (smallLaw μ m) =
      (μ.restrict A).prod (smallLaw μ m) + (μ.restrict Aᶜ).prod (smallLaw μ m) := by
    rw [← Measure.add_prod, Measure.restrict_add_restrict_compl measurableSet_Iic]
  rw [hsplit,Measure.map_add _ _ hf,hlo,hhi,Measure.restrict_add_restrict_compl measurableSet_Iic]

theorem restore_clock (h : G.bounded B) (m i : ℕ) :
    MeasurePreserving (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      if i < m then (p.1.1, unround m p.1.2 p.2.2) else p.2)
      (((cut G m).clocks i).prod (noiseClock G m i)) (G.clocks i) := by
  have := clocks_prob (bounded h m) i
  have := clocks_prob h i
  by_cases hi : i < m
  · have := labelLaw_prob h i
    have := smallLaw_prob (labelLaw G i) m
    have hm : IsProbabilityMeasure ((labelLaw G i).map (rnd m)) :=
      (Measure.isProbabilityMeasure_map_iff (rnd_meas m).aemeasurable).mpr ‹_›
    have he : (cut G m).clocks i = uniform.prod ((labelLaw G i).map (rnd m)) := by
      by_cases ha : i ∈ G.active
      · simp [clocks,cut,labelLaw,hi,ha]
      · simp [clocks,cut,labelLaw,hi,ha,Measure.map_dirac,rnd,(cutoff_pos m).not_gt]
    simp only [he,noiseClock,hi,ite_true]
    have hs := (MeasurePreserving.id ((labelLaw G i).map (rnd m))).prod
      (measurePreserving_snd (μ := uniform) (ν := smallLaw (labelLaw G i) m))
    exact ((MeasurePreserving.id uniform).prod ((unround_map _ m).comp hs)).comp
      (measurePreserving_prodAssoc _ _ _)
  · simp only [noiseClock,hi,ite_false]
    exact measurePreserving_snd

theorem restore_batch (h : G.bounded B) (m k : ℕ) :
    MeasurePreserving (fun p : Batch × Batch => if 0 < k ∧ k ≤ m+1 then p.1 else p.2)
      (((cut G m).batches k).prod (G.batches k)) (G.batches k) := by
  have := batches_prob (bounded h m) k
  have := batches_prob h k
  by_cases hk : 0 < k ∧ k ≤ m+1
  · have he : (cut G m).batches k = G.batches k := by rw [batches,band_eq,ite_eq_left hk]
    simp only [hk,he]
    exact measurePreserving_fst
  · simp only [hk,ite_false]
    exact measurePreserving_snd

section Products
variable {α β γ δ : Type} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ] [MeasurableSpace δ]

/-- Pair corresponding coordinates of two independent countable products.
It suffices to check this on every finite projection. -/
theorem pair_arrays (μ ν : ℕ → Measure α)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (fun p : (ℕ → α) × (ℕ → α) => fun i => (p.1 i,p.2 i))
      ((Measure.infinitePi μ).prod (Measure.infinitePi ν))
      (Measure.infinitePi fun i => (μ i).prod (ν i)) := by
  let f := fun p : (ℕ → α) × (ℕ → α) => fun i => (p.1 i,p.2 i)
  have hf : Measurable f := by unfold f; fun_prop
  refine ⟨hf,((Measure.isProjectiveLimit_infinitePi _).unique ?_).symm⟩
  intro s
  have hp (ρ : ℕ → Measure α) [∀ i, IsProbabilityMeasure (ρ i)] :
      MeasurePreserving s.restrict (Measure.infinitePi ρ) (Measure.pi fun i : s => ρ i) :=
    ⟨by fun_prop, Measure.infinitePi_map_restrict _⟩
  have hq := (measurePreserving_arrowProdEquivProdArrow α α s
    (fun i => μ i) (fun i => ν i)).symm _
  rw [Measure.map_map (by fun_prop : Measurable (s.restrict (π := fun _ => α × α))) hf]
  exact (hq.comp ((hp μ).prod (hp ν))).map_eq

theorem pair_map {μ ν ρ : ℕ → Measure α}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {f : ℕ → α × α → α} (h : ∀ i, MeasurePreserving (f i) ((μ i).prod (ν i)) (ρ i)) :
    MeasurePreserving (fun p : (ℕ → α) × (ℕ → α) => fun i => f i (p.1 i,p.2 i))
      ((Measure.infinitePi μ).prod (Measure.infinitePi ν)) (Measure.infinitePi ρ) := by
  have he : MeasurePreserving (fun w : ℕ → α × α => fun i => f i (w i))
      (Measure.infinitePi fun i => (μ i).prod (ν i)) (Measure.infinitePi ρ) := by
    refine ⟨Measurable.of_eval fun i => (h i).measurable.comp (measurable_pi_apply i),?_⟩
    rw [Measure.infinitePi_map_pi _ (fun i => (h i).measurable)]
    exact congrArg Measure.infinitePi (funext fun i => (h i).map_eq)
  exact he.comp (pair_arrays μ ν)

theorem regroup (a : Measure α) (b : Measure β) (c : Measure γ) (d : Measure δ)
    [IsProbabilityMeasure a] [IsProbabilityMeasure b] [IsProbabilityMeasure c]
    [IsProbabilityMeasure d] :
    MeasurePreserving (fun p : (α × β) × (γ × δ) => ((p.1.1,p.2.1),(p.1.2,p.2.2)))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have hs := (Measure.measurePreserving_swap (μ := b) (ν := c)).prod (MeasurePreserving.id d)
  have hm := (measurePreserving_prodAssoc c b d).comp
    (hs.comp ((measurePreserving_prodAssoc b c d).symm _))
  exact ((measurePreserving_prodAssoc a c (b.prod d)).symm _).comp
    (((MeasurePreserving.id a).prod hm).comp (measurePreserving_prodAssoc a b (c.prod d)))
end Products

theorem restore_map (h : G.bounded B) (m : ℕ) :
    MeasurePreserving (restore m) ((cut G m).sample.prod (noise G m)) G.sample := by
  have := clocks_prob (bounded h m)
  have := batches_prob (bounded h m)
  have := noiseClock_prob h m
  have := batches_prob h
  have hp := regroup (Measure.infinitePi (cut G m).clocks) (Measure.infinitePi (cut G m).batches)
    (Measure.infinitePi (noiseClock G m)) (Measure.infinitePi G.batches)
  exact ((pair_map (restore_clock h m)).prod (pair_map (restore_batch h m))).comp hp

end Sharp.PS.Cut
