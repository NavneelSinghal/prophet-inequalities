module

public import ProphetSecretary.Proofs.Games.NextStream
public import ProphetSecretary.Proofs.Games.FirstWaitBase
public import ProphetSecretary.Proofs.Games.FirstReachLaw
import ProphetSecretary.Proofs.IID.Insertion

/-! The selected stream excess in ps/cap.tex, Lemma lem:first.
Inserting a point at its own time leaves the condition of no earlier
positive offer unchanged. This allows a direct use of the Mecke formula. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Sharp.Cloud

namespace Sharp.PS.First.Stream
open Game Cloud Next

variable {G : Game} {B d : ℝ}

def term (d : ℝ) (E : Set Event) (p : Point) : ℝ≥0∞ :=
  if ∀ a ∈ E, 0 < amount a → p.1 ≤ a.1 then ENNReal.ofReal (p.2-d) else 0

def total (G : Game) (d : ℝ) (w : Draw) :=
  ∑ i ∈ Finset.range w.2.1, term d (offers G w) (w.2.2 i)

theorem term_meas (G : Game) (d : ℝ) :
    Measurable (fun z : Draw × Point => term d (offers G z.1) z.2) := by
  have he (z : Draw × Point) :
      (∀ a ∈ offers G z.1, 0 < amount a → z.2.1 ≤ a.1) ↔
      ∀ i, G.visible (encode z.1) i → 0 < amount (readEvent (encode z.1) i) →
        z.2.1 ≤ (readEvent (encode z.1) i).1 := by
    rw [← events_encode]
    constructor
    · exact fun h i hi => h _ (mem_events.mpr ⟨i,hi,rfl⟩)
    · intro h a ha
      obtain ⟨i,hi,rfl⟩ := mem_events.mp ha
      exact h i hi
  unfold term
  refine Measurable.ite ?_ (measurable_snd.snd.sub measurable_const).ennreal_ofReal measurable_const
  simp_rw [he]
  rw [measurableSet_setOfPred]
  have hw : Measurable (fun z : Draw × Point => encode z.1) := measurable_encode.comp measurable_fst
  refine Measurable.forall fun i => ?_
  have hi := (measurable_readEvent i).comp hw
  exact (measurableSet_setOfPred.mp (hw (G.measurable_visible i))).imp
    ((measurableSet_setOfPred.mp (measurableSet_lt measurable_const hi.snd.snd)).imp
      (measurableSet_setOfPred.mp (measurableSet_le measurable_snd.fst hi.fst)))

theorem total_meas (G : Game) (d : ℝ) : Measurable (total G d) := by
  let g (i : ℕ) (w : Draw) := term d (offers G w) (w.2.2 i)
  have hg (i : ℕ) : Measurable (g i) := (term_meas G d).comp
    (measurable_id.prodMk ((measurable_pi_apply i).comp measurable_snd.snd))
  have hm : Measurable (fun z : ℕ × Draw => ∑ i ∈ Finset.range z.1, g i z.2) :=
    measurable_from_prod_countable_right fun n =>
      Finset.measurable_fun_sum (Finset.range n) (f:=g) fun i _ => hg i
  exact hm.comp (measurable_snd.fst.prodMk measurable_id)

theorem total_integral (h : G.bounded B) [IsFiniteMeasure G.ν] (d : ℝ) :
    (∫⁻ w, total G d w ∂Next.law G) =
      ∫⁻ p, ∫⁻ w, term d (offers G w) p ∂Next.law G ∂uniform.prod G.ν := by
  have := clocks_prob h
  refine IID.Ranked.with_background (Measure.infinitePi G.clocks) (batchLaw G.ν)
    (uniform.prod G.ν) _ (fun w p => term d (offers G w) p) (total_meas G d) (term_meas G d) ?_
  intro a
  let E := (fun i => ((a i).1,i+1,(a i).2)) '' G.active
  let F (C : Set Point) (p : Point) := term d (E ∪ point 0 '' C) p
  have he (C : Set Point) (p : Point) : F (insert p C) p = F C p := by
    unfold F
    rw [image_insert_eq,union_insert]
    simp only [term,forall_mem_insert,point,le_refl,implies_true,true_and]
  have hm : Measurable (fun z : Batch × Point => F (cloud z.1) z.2) :=
    (term_meas G d).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hi : Measurable (fun z : Batch × Point => F (insert z.2 (cloud z.1)) z.2) := by
    simp_rw [he]
    exact hm
  have hh := mecke G.ν F hm hi
  simp_rw [he] at hh
  exact hh

theorem reach_mass_meas (G : Game) : Measurable (fun t => G.sample (reach G t)) := by
  apply Antitone.measurable
  intro t u htu
  exact measure_mono fun _ hw e he hp => htu.trans (hw e he hp)

theorem total_factor (h : G.bounded B) [IsFiniteMeasure G.ν] (d : ℝ) :
    (∫⁻ w, total G d w ∂Next.law G) =
      (∫⁻ t, G.sample (reach G t) ∂uniform) * ∫⁻ y, ENNReal.ofReal (y-d) ∂G.ν := by
  obtain ⟨ρ,hρ,h₁,h₂,he⟩ := law_coupling h (measure_lt_top _ _)
  have hy : Measurable (fun y : ℝ => ENNReal.ofReal (y-d)) :=
    (measurable_id.sub measurable_const).ennreal_ofReal
  rw [total_integral h,← lintegral_prod_mul (reach_mass_meas G).aemeasurable hy.aemeasurable]
  refine lintegral_congr_ae (.of_forall fun p => ?_)
  have hm : Measurable (fun w => term d (offers G w) p) :=
    (term_meas G d).comp (measurable_id.prodMk measurable_const)
  have hr : Measurable ((reach G p.1).indicator (fun _ => ENNReal.ofReal (p.2-d))) :=
    measurable_const.indicator (reach_meas _ _)
  change (∫⁻ w, term d (offers G w) p ∂Next.law G) =
    G.sample (reach G p.1) * ENNReal.ofReal (p.2-d)
  rw [mul_comm,← lintegral_indicator_const (reach_meas G p.1),
    ← h₁.lintegral_comp hr,← h₂.lintegral_comp hm]
  apply lintegral_congr_ae
  filter_upwards [he] with z hz
  simp only [term,Set.indicator,reach,mem_ofPred_eq,hz]

end Sharp.PS.First.Stream
