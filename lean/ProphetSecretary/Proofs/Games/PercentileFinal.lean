module

public import ProphetSecretary.Proofs.Games.PercentileRank

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Percentile
open Game
variable {G : Game} {B x b u : ℝ} {F : Game} {i j : ℕ} {y : ℝ} {μ : Law}

variable {E : Normal}

theorem rank_mono {f g : ℝ} (hf : 0 ≤ f) (h : f ≤ g) : rankBound f ≤ rankBound g := by
  have hg := hf.trans h
  rw [rankBound,rankBound,mul_max_of_nonneg _ _ hf,mul_max_of_nonneg _ _ hg]
  refine max_le_max (mul_le_mul_of_nonneg_right h (by norm_num)) ?_
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]

theorem verified (h : E.valid) (hi : i ∈ E.G.active) (hy : 0 < y)
    (hs : supports (E.G.law i) y) (hne : i ≠ 0 ∨ y ≠ E.d) (hc : 0 < c)
    (hu : c < 0.723) (hR : ∀ t > 0, 0 < E.G.R (i+1) t) :
    rankBound (E.G.beat i y) ≤ (E.G.law i).real (Iio y) := by
  have done (t : ℝ) (ht : 0 < t) (hst : supports (E.G.law i) t) (ha : i = 0 → E.a < t) :=
    rank_of_raise h hi ht hst ha hc hu (Raise.setup h hi ht hst hc (hR _ ht))
  by_cases hia : i = 0 → E.a < y
  · exact done _ hy hs hia
  push Not at hia
  obtain ⟨rfl,hya⟩ := hia
  have hnd := hne.resolve_left (not_not.mpr rfl)
  have ⟨_,_,_,hb,_,_,_,_,_,_,_,_,ha,_,_,hD,_⟩ := h
  have := sample_prob hb
  have hp := (hb.2.2.1 0 hi).1.1
  have hdy : E.d < y := lt_of_le_of_ne (show y ∈ Ici E.d from
    Measure.support_subset_of_isClosed isClosed_Ici
      (hD.mono fun _ hz => hz.elim (fun h => h.ge) (fun h => (ha.trans h.1).le))
      (Cal.support_iff.mp hs)) hnd.symm
  obtain ⟨u,hu,hu',ht⟩ := exists_seq_strictAnti_tendsto y
  have hm : Antitone (fun n => Iio (u n)) := fun _ _ h => Iio_subset_Iio (hu.antitone h)
  have hl := tendsto_measure_iInter_atTop (μ := E.G.law 0)
    (fun n => measurableSet_Iio.nullMeasurableSet) hm ⟨0,measure_ne_top _ _⟩
  have he : (⋂ n, Iio (u n)) =ᵐ[E.G.law 0] Iio y := by
    filter_upwards [hD] with z hz
    simp only [mem_iInter,mem_Iio]
    refine ⟨fun h => ?_,fun h n => lt_trans h (hu' n)⟩
    rcases hz with rfl | hz
    · exact hdy
    obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (hya.trans_lt hz.1))).exists
    exact False.elim (not_lt.mpr hn.le (h n))
  rw [measure_congr he] at hl
  refine ge_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hl)
    (.of_forall fun n => ?_)
  have hm' : 0 < E.G.law 0 (Ioo E.d (u n)) :=
    (Measure.mem_support_iff_forall _).mp (Cal.support_iff.mp hs) _ (Ioo_mem_nhds hdy (hu' n))
  obtain ⟨z,hz,hz',hzs⟩ : ∃ z ∈ Ioo E.d (u n), (z = E.d ∨ z ∈ Ioc E.a E.G.V) ∧
      supports (E.G.law 0) z := by
    by_contra! hno
    apply hm'.ne'
    refine measure_mono_null_ae (t := ∅) ?_ measure_empty
    filter_upwards [hD, Cal.support_ae (E.G.law 0)] with z hz hs hz'
    exact hno z hz' hz hs
  have haz := (hz'.resolve_left hz.1.ne').1
  have hf : E.G.beat 0 y ≤ E.G.beat 0 z :=
    measureReal_mono (fun _ hw => lt_trans hw (hya.trans_lt haz))
  exact (rank_mono measureReal_nonneg hf).trans
    ((done z (hy.trans (hya.trans_lt haz)) hzs (fun _ => haz)).trans
      (measureReal_mono (Iio_subset_Iio hz.2.le)))

end Sharp.PS.Percentile
