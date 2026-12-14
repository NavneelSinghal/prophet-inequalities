module

public import ProphetSecretary.Proofs.Games.ProphetLabelLaw
import Mathlib.Tactic.Ring

/-! The prophet's label derivative in ps/at.tex, Lemma at:variation.
Conditioning on the new label separates the maximum of the rivals from
the positive part of the improvement. Only the latter changes with the law. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology Sharp.Cloud

namespace Sharp.PS.Prophet
open Game

variable {G : Game} {i : ℕ} {B : ℝ} {μ : Law}

theorem rivals_eq (G : Game) (i : ℕ) (w : Sample) :
    G.rivals (i+1) w = (G.without (i+1)).M w := by
  unfold rivals M
  congr 1
  ext e
  constructor
  · rintro ⟨⟨j,hj,rfl⟩|⟨p,hp,rfl⟩,hne⟩
    · exact Or.inl ⟨j,⟨hj,hne.resolve_left (Nat.succ_ne_zero _)⟩,rfl⟩
    · exact Or.inr ⟨p,hp,rfl⟩
  · rintro (⟨j,⟨hj,hne⟩,rfl⟩|⟨p,hp,rfl⟩)
    · exact ⟨Or.inl ⟨j,hj,rfl⟩,Or.inr hne⟩
    · exact ⟨Or.inr ⟨p,hp,rfl⟩,Or.inr (Nat.succ_ne_zero _).symm⟩

private theorem refresh_events (hi : i ∈ G.active) (μ : Law) (p : ℝ × ℝ) (w : Sample) :
    (G.change i μ).events (refresh i p w) =
      insert (p.1,i+1,p.2) ((G.without (i+1)).events w) := by
  ext e
  constructor
  · rintro (⟨j,hj,rfl⟩|⟨q,hq,rfl⟩)
    · by_cases hji : j = i
      · subst j; exact Or.inl (by simp [refresh])
      · exact Or.inr (.inl ⟨j,⟨hj,by omega⟩,by simp [refresh,hji]⟩)
    · exact Or.inr (.inr ⟨q,hq,rfl⟩)
  · rintro (rfl | (⟨j,⟨hj,hji⟩,rfl⟩|⟨q,hq,rfl⟩))
    · exact Or.inl ⟨i,hi,by simp [refresh]⟩
    · have hne : j ≠ i := by omega
      exact Or.inl ⟨j,hj,by simp [refresh,hne]⟩
    · exact Or.inr ⟨q,hq,rfl⟩

theorem rivals_meas (G : Game) (i : ℕ) : Measurable (G.rivals (i+1)) := by
  rw [funext (rivals_eq G i)]
  exact measurable_M _

theorem rivals_nonneg (G : Game) (i : ℕ) (w : Sample) : 0 ≤ G.rivals (i+1) w := by
  rw [rivals_eq]
  exact M_nonneg _ _

private theorem rival_bounds (h : G.bounded B) (i : ℕ) :
    ∀ᵐ w ∂G.sample, BddAbove (insert (0:ℝ) (amount '' (G.without (i+1)).events w)) ∧
      G.rivals (i+1) w ≤ B := by
  filter_upwards [amounts_bounded h] with w hw
  have ha : ∀ e ∈ (G.without (i+1)).events w, amount e ≤ B := by
    rintro e (⟨j,hj,rfl⟩|⟨p,hp,rfl⟩)
    · exact hw _ (.inl ⟨j,hj.1,rfl⟩)
    · exact hw _ (.inr ⟨p,hp,rfl⟩)
  rw [rivals_eq]
  refine ⟨⟨B,?_⟩,M_le_of_forall h.1 ha⟩
  rintro _ (rfl|⟨e,he,rfl⟩)
  · exact h.1
  · exact ha e he

theorem rivals_integrable (h : G.bounded B) (i : ℕ) : Integrable (G.rivals (i+1)) G.sample := by
  have := sample_prob h
  refine Integrable.of_bound (rivals_meas G i).aestronglyMeasurable B ?_
  filter_upwards [rival_bounds h i] with w hw
  rw [Real.norm_eq_abs,abs_of_nonneg (rivals_nonneg G i w)]
  exact hw.2

private theorem improvement_integrable (h : G.bounded B) (i : ℕ) (x : ℝ) :
    Integrable (fun w => pos (x-G.rivals (i+1) w)) G.sample := by
  have := sample_prob h
  have hm : Measurable (fun w => pos (x-G.rivals (i+1) w)) :=
    (measurable_const.sub (rivals_meas G i)).max measurable_const
  refine Integrable.of_bound hm.aestronglyMeasurable (pos x) (.of_forall fun w => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ pos (x-G.rivals (i+1) w) from le_max_right _ _)]
  exact max_le_max (sub_le_self _ (rivals_nonneg G i w)) le_rfl

theorem excess_meas (h : G.bounded B) (i : ℕ) : Measurable (G.excess (i+1)) := by
  have := sample_prob h
  have hm : Measurable (fun z : ℝ × Sample => pos (z.1-G.rivals (i+1) z.2)) :=
    (measurable_fst.sub ((rivals_meas G i).comp measurable_snd)).max measurable_const
  have hs : StronglyMeasurable (G.excess (i+1)) := hm.stronglyMeasurable.integral_prod_right'
  exact hs.measurable

theorem excess_integrable (h : G.bounded B) (i : ℕ) (ho : Offer μ) :
    Integrable (G.excess (i+1)) μ := by
  have := sample_prob h
  refine ho.2.2.mono' (excess_meas h i).aestronglyMeasurable ?_
  filter_upwards [ho.2.1] with x hx
  have hn : 0 ≤ G.excess (i+1) x := integral_nonneg fun _ => le_max_right _ _
  rw [Real.norm_eq_abs,abs_of_nonneg hn]
  have hle := integral_mono (improvement_integrable h i x) (integrable_const x)
    (fun w => max_le (sub_le_self _ (rivals_nonneg G i w)) hx)
  rw [integral_const,probReal_univ,one_smul] at hle
  exact hle

theorem change_P (h : G.bounded B) (hi : i ∈ G.active) (ho : Offer μ)
    (hu : ∀ᵐ x ∂μ, x ≤ B) :
    (G.change i μ).P = G.J + ((∫ w, G.rivals (i+1) w ∂G.sample) +
      ∫ x, G.excess (i+1) x ∂μ) := by
  have := ho.1
  have := sample_prob h
  have hc := bounded_change h i ho hu
  have mp := refresh_change h hi hc
  have hint := mp.integrable_comp_of_integrable (integrable_M hc)
  let R := ∫ w, G.rivals (i+1) w ∂G.sample
  have he (p : ℝ × ℝ) :
      (∫ w, (G.change i μ).M (refresh i p w) ∂G.sample) = R + G.excess (i+1) p.2 := by
    unfold R excess
    rw [← integral_add (rivals_integrable h i) (improvement_integrable h i _)]
    apply integral_congr_ae
    filter_upwards [rival_bounds h i] with w hw
    rw [M,refresh_events hi,maximum,image_insert_eq,insert_comm,csSup_insert hw.1 (insert_nonempty _ _)]
    change max p.2 ((G.without (i+1)).M w) = _
    rw [← rivals_eq]
    change max p.2 (G.rivals (i+1) w) = G.rivals (i+1) w + pos (p.2-G.rivals (i+1) w)
    rw [pos,← sub_eq_iff_eq_add',← max_sub_sub_right,sub_self]
  rw [P,← integral_pull mp (G.change i μ).measurable_M]
  apply congrArg (fun y => G.J + y)
  rw [integral_prod (fun z => (G.change i μ).M (refresh i z.1 z.2)) hint]
  simp_rw [he]
  have hsum : Measurable (fun x => R + G.excess (i+1) x) :=
    measurable_const.add (excess_meas h i)
  rw [integral_pull measurePreserving_snd hsum,
    integral_add (integrable_const R) (excess_integrable h i ho),integral_const,probReal_univ,one_smul]

theorem label (h : G.Enlarged) (i : ℕ) (hi : i ∈ G.active) (μ : Law) (ho : Offer μ)
    (hu : ∃ B, ∀ᵐ x ∂μ, x ≤ B) :
    HasDerivWithinAt (fun ε => (G.change i (mix (G.law i) μ ε)).P)
      ((∫ x, G.excess (i+1) x ∂μ) - ∫ x, G.excess (i+1) x ∂G.law i) (Ici 0) 0 := by
  obtain ⟨B,hB⟩ := h.1
  obtain ⟨C,hC⟩ := hu
  have hF := Prize.widen hB (le_max_left B C)
  have hm : ∀ᵐ x ∂μ, x ≤ max B C := hC.mono fun _ hx => hx.trans (le_max_right _ _)
  obtain ⟨hl,ha⟩ := hF.2.2.1 i hi
  let L := ∫ x, G.excess (i+1) x ∂G.law i
  let R := ∫ x, G.excess (i+1) x ∂μ
  let c := G.J + ((∫ w, G.rivals (i+1) w ∂G.sample) + L)
  have hd : HasDerivAt (fun ε : ℝ => c + ε * (R - L)) (R-L) 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (R-L)).const_add c)
  refine hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (show (0:ℝ) ∈ Ici 0 from le_rfl)
  filter_upwards [Icc_mem_nhdsGE (zero_lt_one : (0:ℝ)<1)] with ε hε
  have hmix : ∀ᵐ x ∂mix (G.law i) μ ε, x ≤ max B C := ae_add_measure_iff.mpr
    ⟨Measure.ae_smul_measure ha _,Measure.ae_smul_measure hm _⟩
  rw [change_P hF hi (mix_offer hl ho hε) hmix,mix,
    integral_add_measure ((excess_integrable hF i hl).smul_measure ENNReal.ofReal_ne_top)
      ((excess_integrable hF i ho).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal (sub_nonneg.mpr hε.2),
    ENNReal.toReal_ofReal hε.1,smul_eq_mul,smul_eq_mul]
  unfold c R L
  ring

end Sharp.PS.Prophet
