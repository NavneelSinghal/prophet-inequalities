module

public import ProphetSecretary.Proofs.Games.FloorData
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

/-! Locating a rival mark in the middle range. The two excess estimates
separate the probabilities at the endpoints. We select a realized maximum
with a large enough cumulative probability, allowing atoms in the laws. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Floor
open Game

variable {G : Game} {j : ℕ} {B b : ℝ}

private theorem rival_meas (G : Game) (j : ℕ) : Measurable (G.rivals j) := by
  cases j with
  | zero =>
    rw [show G.rivals 0 = G.M by funext w; exact Cal.rivals_stream G w]
    exact G.measurable_M
  | succ i => exact Prophet.rivals_meas G i

private theorem rival_nonneg (G : Game) (j : ℕ) (w : Sample) : 0 ≤ G.rivals j w := by
  cases j with
  | zero => rw [Cal.rivals_stream]; exact G.M_nonneg w
  | succ i => exact Prophet.rivals_nonneg G i w

private theorem gain_int (h : G.bounded B) (j : ℕ) (x : ℝ) :
    Integrable (fun w => pos (x-G.rivals j w)) G.sample := by
  have := sample_prob h
  have hm : Measurable (fun w => pos (x-G.rivals j w)) :=
    (measurable_const.sub (rival_meas G j)).max measurable_const
  refine Integrable.of_bound hm.aestronglyMeasurable (pos x) (.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ pos (x-G.rivals j w) from le_max_right _ _)]
  exact max_le_max (sub_le_self _ (rival_nonneg G j w)) le_rfl

private theorem low_bound (h : G.bounded B) (j : ℕ) (b : ℝ) :
    H G j (b/8) * (b/8) ≤ G.excess j (b/4) := by
  have := sample_prob h
  have hm : MeasurableSet {w | G.rivals j w ≤ b/8} :=
    measurableSet_le (rival_meas _ _) measurable_const
  have hi := (integrable_const (μ := G.sample) (b/8)).indicator hm
  have hl := integral_mono hi (gain_int h j (b/4)) (by
    intro w
    simp only [Set.indicator,mem_ofPred_eq,pos]
    split
    · exact le_max_of_le_left (by linarith)
    · exact le_max_right _ _)
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul] at hl
  exact hl

private theorem high_bound (h : G.bounded B) (j : ℕ) (hb : 0 < b) :
    G.excess j b ≤ H G j b * (b/4) + H G j (3*b/4) * (3*b/4) := by
  have := sample_prob h
  have hm (x : ℝ) : MeasurableSet {w | G.rivals j w ≤ x} :=
    measurableSet_le (rival_meas _ _) measurable_const
  have hi := (integrable_const (μ := G.sample) (b/4)).indicator (hm b)
  have hk := (integrable_const (μ := G.sample) (3*b/4)).indicator (hm (3*b/4))
  have hl := integral_mono (gain_int h j b) (hi.add hk) (by
    intro w
    have := rival_nonneg G j w
    simp only [Pi.add_apply,Set.indicator,mem_ofPred_eq,pos]
    split_ifs <;> apply max_le <;> linarith)
  simp only [Pi.add_def] at hl
  rw [integral_add hi hk,integral_indicator (hm b),integral_indicator (hm _),
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul] at hl
  exact hl

/-- If almost every outcome below x has rank at most r, the probability
of the whole interval is at most r. Use a countable cofinal family of
sublevel sets so the conclusion also holds at jumps of the distribution. -/
private theorem rank_bound (h : G.bounded B) {x r : ℝ} (hr : 0 ≤ r)
    (hsmall : ∀ᵐ w ∂G.sample, G.rivals j w ≤ x → H G j (G.rivals j w) ≤ r) :
    H G j x ≤ r := by
  have := sample_prob h
  let D (t : ℝ) := {w | G.rivals j w ≤ t}
  have hm : Monotone D := fun _ _ hab _ hw => le_trans hw hab
  obtain ⟨A,hA,hc,hco⟩ :=
    exists_countable_subset_mem_closure_inter_Ici {y | H G j y ≤ r}
  have hd : DirectedOn (Function.onFun (· ⊆ ·) D) A := by
    intro a ha b hb
    rcases le_total a b with hl|hl
    · exact ⟨b,hb,hm hl,Subset.rfl⟩
    · exact ⟨a,ha,Subset.rfl,hm hl⟩
  have hu : D x ≤ᵐ[G.sample] ⋃ y ∈ A, D y := by
    filter_upwards [hsmall] with w hw hx
    obtain ⟨y,hy,hyw⟩ := Set.Nonempty.of_closure ⟨_,hco _ (hw hx)⟩
    exact mem_iUnion₂.mpr ⟨y,hy,hyw⟩
  apply ENNReal.toReal_le_of_le_ofReal hr
  refine (measure_mono_ae hu).trans ?_
  rw [measure_biUnion_eq_iSup hc hd]
  exact iSup_le fun y => iSup_le fun hy =>
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hr).mpr (hA hy)

private theorem event_support (h : G.bounded B) :
    ∀ᵐ w ∂G.sample, ∀ e ∈ G.events w, 0 < amount e →
      source e ∈ G.indices ∧ supports (G.marks (source e)) (amount e) := by
  have hall : ∀ᵐ w ∂G.sample, ∀ t, G.visible w t → 0 < amount (readEvent w t) →
      source (readEvent w t) ∈ G.indices ∧
        supports (G.marks (source (readEvent w t))) (amount (readEvent w t)) := by
    refine ae_all_iff.mpr ?_
    rintro (i|⟨k,l⟩)
    · by_cases hi : i ∈ G.active
      · filter_upwards [(mark_marginal h i hi).quasiMeasurePreserving.ae
          (Cal.support_ae (G.law i))] with w hw _ _
        exact ⟨Or.inr ⟨i,hi,rfl⟩,hw⟩
      · exact .of_forall fun _ h' => (hi h').elim
    · have hp : ∀ᵐ x ∂normalize (G.ν.restrict (band k)), 0 < x → supports G.ν x := by
        apply normalized_ae _ (fun hx => (lt_irrefl _ hx).elim)
        exact ae_restrict_of_ae ((Cal.support_ae _).mono fun _ hx _ => hx)
      filter_upwards [(tape_mark_marginal h k l).quasiMeasurePreserving.ae hp] with w hw _ hx
      exact ⟨mem_insert _ _,hw hx⟩
  filter_upwards [hall] with w hw e he
  obtain ⟨i,hi,rfl⟩ := mem_events.mp he
  exact hw i hi

private theorem rival_attained (h : G.bounded B) (j : ℕ) :
    ∀ᵐ w ∂G.sample, 0 < G.rivals j w →
      ∃ i ∈ G.indices, (j = 0 ∨ i ≠ j) ∧ supports (G.marks i) (G.rivals j w) := by
  filter_upwards [locally_finite h,event_support h] with w hf hs hr
  let E := {e ∈ G.events w | j = 0 ∨ source e ≠ j}
  let x := G.rivals j w / 2
  have hx : 0 < x := half_pos hr
  have hl (y : ℝ) (hy : 0 ≤ y) (he : ∀ e ∈ E, amount e ≤ y) :
      y ∈ upperBounds (insert 0 (amount '' E)) := by
    rintro _ (rfl|⟨e,he',rfl⟩)
    · exact hy
    · exact he _ he'
  have hn : {e ∈ E | x < amount e}.Nonempty := by
    by_contra hn
    have hu := hl x hx.le (fun e he => le_of_not_gt fun h' => hn ⟨e,he,h'⟩)
    exact (half_lt_self hr).not_ge (csSup_le (insert_nonempty _ _) hu)
  have he : {e ∈ E | x < amount e}.Finite :=
    (hf x hx).subset (fun _ ha => ⟨ha.1.1,ha.2⟩)
  obtain ⟨e,⟨hem,hxe⟩,hmax⟩ := exists_max_image _ amount he hn
  have hu := hl (amount e) (hx.trans hxe).le (by
    intro a ha
    rcases le_or_gt (amount a) x with h'|h'
    · exact h'.trans hxe.le
    · exact hmax _ ⟨ha,h'⟩)
  have heq : G.rivals j w = amount e :=
    le_antisymm (csSup_le (insert_nonempty _ _) hu)
      (le_csSup ⟨_,hu⟩ (Or.inr ⟨e,hem,rfl⟩))
  obtain ⟨hi,hp⟩ := hs e hem.1 (hx.trans hxe)
  exact ⟨source e,hi,hem.2,heq.symm ▸ hp⟩

theorem middle_rival (h : G.Extremal) (hb : 0 < b) (hh : 0 < H G j b)
    (he : G.excess j b ≥ 0.49 * b * H G j b)
    (hl : G.excess j (b/4) ≤ 0.033 * b * H G j b) :
    ∃ i ∈ G.indices, (j = 0 ∨ i ≠ j) ∧ ∃ y ∈ Icc (b/8) (3*b/4),
      supports (G.marks i) y ∧ 0.05 * H G j b ≤ H G j y := by
  obtain ⟨B,hB⟩ := h.1.1
  have := sample_prob hB
  have hlo : H G j (b/8) ≤ 0.3 * H G j b := by
    apply le_of_mul_le_mul_left _ hb
    linarith only [(low_bound hB j b).trans hl, mul_pos hb hh]
  have hhi : 0.3 * H G j b < H G j (3*b/4) := by
    apply lt_of_mul_lt_mul_left _ hb.le
    linarith only [he.trans (high_bound hB j hb),mul_pos hb hh]
  by_contra hn
  apply hhi.not_ge
  apply rank_bound hB (by positivity)
  filter_upwards [rival_attained hB j] with w hw hmax
  rcases le_or_gt (G.rivals j w) (b/8) with hw'|hw'
  · exact (measureReal_mono (μ := G.sample) (s₁ := {z | G.rivals j z ≤ G.rivals j w})
      (s₂ := {z | G.rivals j z ≤ b/8}) (fun _ h' => le_trans h' hw')).trans hlo
  obtain ⟨i,hi,hij,hs⟩ := hw (lt_trans (by positivity) hw')
  have hx : H G j (G.rivals j w) < 0.05 * H G j b :=
    lt_of_not_ge fun ht => hn ⟨i,hi,hij,_,⟨hw'.le,hmax⟩,hs,ht⟩
  linarith only [hx,hh]

end Sharp.PS.Floor
