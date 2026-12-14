module

public import ProphetSecretary.Proofs.Games.SmallSums
import Mathlib.Tactic.Linarith

/-! Truncation keeps label clocks fixed. A discarded amount y can change
survival only in the final y/J units of time. Bound the corresponding
probabilities for labels and Poisson bands by integrating over marks. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Small
open Game Slots

variable {G : Game} {B J t : ℝ} {μ : Law} {f : ℝ → ℝ}

private def region (J : ℝ) (f : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | 1 - f p.2 / J < p.1}

private theorem region_meas (J : ℝ) (hf : Measurable f) :
    MeasurableSet (region J f) :=
  measurableSet_lt (measurable_const.sub ((hf.comp measurable_snd).div_const J)) measurable_fst

private theorem region_le [SFinite μ] (hJ : 0 < J) (hf : Measurable f)
    (hi : Integrable f μ) (hn : 0 ≤ᵐ[μ] f) :
    uniform.prod μ (region J f) ≤ ENNReal.ofReal ((∫ x, f x ∂μ) / J) := by
  rw [Measure.prod_apply_symm (region_meas J hf),← integral_div,
    ofReal_integral_eq_lintegral_ofReal (hi.div_const J) (hn.mono fun _ hx => div_nonneg hx hJ.le)]
  refine lintegral_mono fun x => ?_
  change uniform (Ioi (1 - f x / J)) ≤ _
  rw [uniform,Measure.restrict_apply measurableSet_Ioi]
  refine (measure_mono (show Ioi (1-f x/J) ∩ Ioc 0 1 ⊆ Ioc (1-f x/J) 1 from
    fun _ hx => ⟨hx.1,hx.2.2⟩)).trans_eq ?_
  rw [Real.volume_Ioc,sub_sub_cancel]

private def badLabels (G : Game) (m : ℕ) :=
  ⋃ i : G.active, (fun w : Sample => w.1 i) ⁻¹' region G.J (missing m i)

private def badStream (G : Game) (m : ℕ) :=
  ⋃ k, (fun w : Sample => w.2 k) ⁻¹' (avoid (region G.J (fun x => min x (Cut.cutoff m))))ᶜ

private theorem labels_bound (h : G.bounded B) (hJ : 0 < G.J) (m : ℕ)
    (hs : Summable (fun i : G.active => ∫ x, missing m i x ∂G.law i)) :
    G.sample.real (badLabels G m) ≤ labels G m / G.J := by
  have hn (i : G.active) : 0 ≤ᵐ[G.law i] missing m i :=
    (h.2.2.1 i i.2).1.2.1.mono fun _ hx => missing_nonneg m i hx
  have hp (i : G.active) : 0 ≤ ∫ x, missing m i x ∂G.law i := integral_nonneg_of_ae (hn i)
  apply (ENNReal.ofReal_le_ofReal_iff (div_nonneg (tsum_nonneg hp) hJ.le)).mp
  have := sample_prob h
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),← tsum_div_const,
    ENNReal.ofReal_tsum_of_nonneg (fun i => div_nonneg (hp i) hJ.le) (hs.div_const G.J)]
  refine (measure_iUnion_le _).trans (tsum_le_tsum fun i => ?_)
  have ho := (h.2.2.1 i i.2).1
  have := ho.1
  have hf : Measurable (missing m i) := by
    unfold missing
    by_cases hi : (i : ℕ) < m <;> simp only [hi,ite_true,ite_false] <;> fun_prop
  have hi : Integrable (missing m i) (G.law i) := by
    refine ho.2.2.mono' hf.aestronglyMeasurable ?_
    filter_upwards [hn i] with x hx
    rw [norm_eq_abs,abs_of_nonneg hx]
    unfold missing
    split
    · exact min_le_left _ _
    · exact le_rfl
  rw [(label_marginal h i i.2).measure_preimage (region_meas _ hf).nullMeasurableSet]
  exact region_le hJ hf hi (hn i)

private theorem avoid_bound (ν : Law) [IsFiniteMeasure ν] {A : Set (ℝ × ℝ)}
    (hA : MeasurableSet A) : batchLaw ν (avoid A)ᶜ ≤ uniform.prod ν A := by
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (batchLaw ν).real (avoid A)ᶜ ≤ (uniform.prod ν).real A
  rw [measureReal_compl (avoid_measurable hA),probReal_univ,measureReal_def,
    avoid_probability _ hA,ENNReal.toReal_ofReal (exp_pos _).le]
  linarith [add_one_le_exp (-(uniform.prod ν).real A)]

private theorem stream_bound (h : G.bounded B) (hJ : 0 < G.J) (hm : Means G) (m : ℕ) :
    G.sample.real (badStream G m) ≤ streams G m / G.J := by
  have := sample_prob h
  have := band_finite h
  let f := fun x => min x (Cut.cutoff m)
  have hf : Measurable f := measurable_id.min measurable_const
  have hn : 0 ≤ᵐ[G.ν] f := h.2.2.2.1.mono fun _ hx => le_min hx.1 (Cut.cutoff_pos m).le
  have hi : Integrable f G.ν := by
    refine hm.2.mono' hf.aestronglyMeasurable ?_
    filter_upwards [hn] with x hx
    rw [norm_eq_abs,abs_of_nonneg hx]
    exact min_le_left _ _
  have he : G.ν = Measure.sum (fun k => G.ν.restrict (band k)) := by
    rw [← Measure.restrict_iUnion band_disjoint band_measurable,band_cover,
      Measure.restrict_eq_self_of_ae_mem (h.2.2.2.1.mono fun _ hx => hx.1)]
  have : SFinite G.ν := by rw [he]; infer_instance
  apply (ENNReal.ofReal_le_ofReal_iff (div_nonneg (integral_nonneg_of_ae hn) hJ.le)).mp
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine (measure_iUnion_le _).trans (le_trans ?_ (region_le hJ hf hi hn))
  have hA := region_meas G.J hf
  have he' : uniform.prod G.ν = Measure.sum (fun k => uniform.prod (G.ν.restrict (band k))) := by
    rw [← Measure.prod_sum_right,← he]
  rw [he',Measure.sum_apply _ hA]
  refine tsum_le_tsum fun k => ?_
  exact ((batch_marginal h k).measure_preimage
    (avoid_measurable hA).compl.nullMeasurableSet).le.trans (avoid_bound _ hA)

private theorem agree (h : G.bounded B) (hb : G.bonus = 0) (hJ : 0 < G.J)
    (m j : ℕ) {w : Sample} (ht : ∀ e ∈ G.events w, e.1 ∈ Ioc (0:ℝ) 1)
    (hw : ∀ k, ∀ p ∈ cloud (w.2 k), p.2 ∈ band k)
    (hl : w ∉ badLabels G m) (hs : w ∉ badStream G m) :
    G.H j t w ↔ G.H j t (Cut.out m w) := by
  let price (z : Sample) (e : Event) :=
    G.price {a ∈ {a ∈ G.events z | j = 0 ∨ source a ≠ j} | a.1 < e.1} e
  have he (e : Event) : price (Cut.out m w) e = price w e := by
    simp only [price,withheld_price,Cut.out,Prod.map_fst,id_eq]
  constructor
  · rintro hr e ⟨⟨he',hj⟩,hp⟩
    change price (Cut.out m w) e < amount e at hp
    rw [he e] at hp
    have hpos : 0 < amount e :=
      (mul_nonneg (show 0 ≤ remaining e from le_max_left _ _) hJ.le).trans_lt
        ((wait_le_price h hb _ _).trans_lt hp)
    refine hr e ⟨⟨?_,hj⟩,hp⟩
    rcases he' with ⟨i,hi,rfl⟩|⟨p,hp',rfl⟩
    · have hmark : Cut.mark m i (w.1 i).2 = (w.1 i).2 := by
        change 0 < Cut.mark m i (w.1 i).2 at hpos
        by_cases him : i < m
        · by_cases hx : Cut.cutoff m < (w.1 i).2
          · simp [Cut.mark,Cut.rnd,him,hx]
          · simp [Cut.mark,Cut.rnd,him,hx] at hpos
        · simp [Cut.mark,him] at hpos
      exact Or.inl ⟨i,hi,by simp [Cut.out,hmark]⟩
    · rw [Cut.stream_out w hw] at hp'
      exact Or.inr ⟨p,hp'.1,rfl⟩
  · rintro hr e ⟨⟨he',hj⟩,hp⟩
    change price w e < amount e at hp
    refine hr e ⟨⟨?_,hj⟩,(he e).trans_lt hp⟩
    have hrem : 1-e.1 ≤ remaining e :=
      le_max_of_le_right (le_min (sub_le_self 1 (ht _ he').1.le) le_rfl)
    have hlate : 1 - amount e / G.J < e.1 := sub_lt_comm.mpr ((lt_div_iff₀ hJ).mpr
      ((mul_le_mul_of_nonneg_right hrem hJ.le).trans_lt ((wait_le_price h hb _ _).trans_lt hp)))
    rcases he' with ⟨i,hi,rfl⟩|⟨p,hp',rfl⟩
    · by_cases hk : i < m ∧ Cut.cutoff m < (w.1 i).2
      · exact Or.inl ⟨i,hi,by simp [Cut.out,Cut.mark,Cut.rnd,hk.1,hk.2]⟩
      · apply (hl (mem_iUnion.mpr ⟨⟨i,hi⟩,?_⟩)).elim
        change 1 - missing m i (w.1 i).2 / G.J < (w.1 i).1
        unfold missing
        split
        next hlt =>
          rw [min_eq_left (le_of_not_gt (fun h => hk ⟨hlt,h⟩))]
          exact hlate
        exact hlate
    · refine Or.inr ⟨p,?_,rfl⟩
      rw [Cut.stream_out w hw]
      refine ⟨hp',lt_of_not_ge fun hsmall => ?_⟩
      obtain ⟨k,hk⟩ := mem_iUnion.mp hp'
      refine hs (mem_iUnion.mpr ⟨k,fun hd => disjoint_left.mp hd hk ?_⟩)
      change 1 - min p.2 (Cut.cutoff m) / G.J < p.1
      rw [min_eq_left hsmall]
      exact hlate

theorem reach_error (h : G.Enlarged) (hJ : 0 < G.J) (hm : Means G) (m j : ℕ)
    {t : ℝ} (_ht : t ∈ Icc (0:ℝ) 1) :
    |reach G j t - truncated G m j t| ≤ loss G m := by
  obtain ⟨B,hB⟩ := h.1
  have := sample_prob hB
  have mp := Cut.out_map hB m
  let A := {w | G.H j t w}
  have ha : MeasurableSet A := measurableSet_setOfPred.mpr
    ((measurable_H hB h.2.1 j).comp (measurable_id.prodMk measurable_const))
  have he : symmDiff A (Cut.out m ⁻¹' A) ≤ᵐ[G.sample] badLabels G m ∪ badStream G m := by
    filter_upwards [times_ae hB,Cut.cloud_band hB] with w ht hw hd
    by_contra hn
    have hh := agree (t:=t) hB h.2.1 hJ m j ht hw (fun hl => hn (Or.inl hl))
      (fun hs => hn (Or.inr hs))
    rcases mem_symmDiff.mp hd with ⟨ha,hb⟩|⟨hb,ha⟩
    · exact hb (hh.mp ha)
    · exact ha (hh.mpr hb)
  change |G.sample.real A - (Cut.cut G m).sample.real A| ≤ _
  rw [← mp.measureReal_preimage ha.nullMeasurableSet,loss,add_div]
  refine (abs_measureReal_sub_le_measureReal_symmDiff ha.nullMeasurableSet
    (mp.measurable ha).nullMeasurableSet).trans ?_
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae he)).trans
    ((measureReal_union_le _ _).trans (add_le_add (labels_bound hB hJ m (missing_summable h hm m))
      (stream_bound hB hJ hm m)))

end Sharp.PS.Small
