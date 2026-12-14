module

public import ProphetSecretary.Proofs.Games.Sample
import Mathlib.Tactic.Linarith

/-! Policy evaluation on the sample arrays. No regularity assumption on
the sample is used in the proof that measurable decisions give a measurable
stopping event, including the fallback used on ties. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped Classical ENNReal Sharp.Cloud

namespace Sharp.Game

variable {G : Game} {r : Policy} {B : ℝ}

theorem measurable_event (G : Game) {e : Sample → Event} (he : Measurable e) :
    MeasurableSet {ω | e ω ∈ G.events ω} := by
  simp_rw [mem_events]
  rw [measurableSet_setOfPred]
  apply Measurable.exists
  intro t
  exact (measurableSet_setOfPred.mp (measurable_visible G t)).and
    (measurableSet_setOfPred.mp (measurableSet_eq_fun (measurable_readEvent t) he))

abbrev candidates (G : Game) (r : Policy) (z : ℝ × Sample) :=
  eligible r z.1 (G.events z.2)

def uniqueAt (G : Game) (r : Policy) (t : Ticket) (z : ℝ × Sample) :=
  readEvent z.2 t ∈ G.candidates r z ∧ ∀ j, readEvent z.2 j ∈ G.candidates r z →
    (readEvent z.2 t).1 < (readEvent z.2 j).1 ∨ readEvent z.2 j = readEvent z.2 t

theorem uniqueAt_iff (G : Game) (r : Policy) (t : Ticket) (z : ℝ × Sample) :
    G.uniqueAt r t z ↔ firstIn (G.candidates r z) (readEvent z.2 t) ∧
      ∀ e, firstIn (G.candidates r z) e → e = readEvent z.2 t := by
  constructor
  · intro h
    constructor
    · refine ⟨h.1,fun e he => ?_⟩
      obtain ⟨j,_,rfl⟩ := mem_events.mp he.1
      exact (h.2 j he).elim le_of_lt (fun heq => le_of_eq (congrArg Prod.fst heq.symm))
    · intro e he
      obtain ⟨j,_,rfl⟩ := mem_events.mp he.1.1
      exact (h.2 j he.1).resolve_left (not_lt.mpr (he.2 _ h.1))
  · rintro ⟨hf,hu⟩
    refine ⟨hf.1,fun j hj => ?_⟩
    by_cases h : (readEvent z.2 t).1 < (readEvent z.2 j).1
    · exact Or.inl h
    · exact Or.inr (hu _ ⟨hj,fun e he => (le_of_not_gt h).trans (hf.2 e he)⟩)

theorem play_preimage (G : Game) (r : Policy) (z : ℝ × Sample) (s : Set Event) :
    G.play r z ∈ s ↔ (∃ t, G.uniqueAt r t z ∧ readEvent z.2 t ∈ s) ∨
      (¬(∃ t, G.uniqueAt r t z)) ∧ expiry ∈ s := by
  change first (G.candidates r z) ∈ s ↔ _
  by_cases hu : ∃! e, firstIn (G.candidates r z) e
  · obtain ⟨t,_,ht⟩ := mem_events.mp hu.exists.choose_spec.1.1
    have hu' : G.uniqueAt r t z := by
      rw [uniqueAt_iff,ht]
      exact ⟨hu.exists.choose_spec,fun e h => hu.unique h hu.exists.choose_spec⟩
    rw [first,dite_eq_left hu]
    refine ⟨fun hs => Or.inl ⟨t,hu',ht.symm ▸ hs⟩, ?_⟩
    rintro (⟨j,hj,hj'⟩ | ⟨hno,_⟩)
    · rwa [hu.unique hu.exists.choose_spec ((uniqueAt_iff G r j z).mp hj).1]
    · exact (hno ⟨t,hu'⟩).elim
  · have hn : ¬∃ t, G.uniqueAt r t z := by
      rintro ⟨t,ht⟩
      exact hu ⟨_,(uniqueAt_iff G r t z).mp ht⟩
    rw [first,dite_eq_right hu]
    exact ⟨fun h => Or.inr ⟨hn,h⟩,fun h => h.elim
      (fun ⟨j,hj,_⟩ => (hn ⟨j,hj⟩).elim) And.right⟩

theorem measurable_play
    (h : ∀ t, MeasurableSet {z : ℝ × Sample | readEvent z.2 t ∈ G.candidates r z}) :
    Measurable (G.play r) := by
  have he (t : Ticket) : Measurable (fun z : ℝ × Sample => readEvent z.2 t) :=
    (measurable_readEvent t).comp measurable_snd
  have hu (t : Ticket) : Measurable (G.uniqueAt r t) := by
    refine (measurableSet_setOfPred.mp (h t)).and (Measurable.forall fun j => ?_)
    exact (measurableSet_setOfPred.mp (h j)).imp
      ((measurableSet_setOfPred.mp (measurableSet_lt (he t).fst (he j).fst)).or
      (measurableSet_setOfPred.mp (measurableSet_eq_fun (he j) (he t))))
  intro s hs
  change MeasurableSet {z | G.play r z ∈ s}
  simp_rw [play_preimage]
  rw [measurableSet_setOfPred]
  exact (Measurable.exists fun t => (hu t).and (measurableSet_setOfPred.mp (he t hs))).or
    ((Measurable.exists hu).not.and measurable_const)


theorem legal_of_decisions
    (hd : ∀ e : Sample → Event, Measurable e →
      MeasurableSet {z : ℝ × Sample | e z.2 ∈ G.candidates r z})
    (hf : ∀ᵐ z ∂uniform.prod G.sample, (G.candidates r z).Nonempty →
      ∃ e, firstIn (G.candidates r z) e) : G.Legal r :=
  ⟨measurable_play fun t => hd _ (measurable_readEvent t), hd, hf⟩

theorem play_mem_or_expiry (G : Game) (r : Policy) (z : ℝ × Sample) :
    G.play r z ∈ G.events z.2 ∨ G.play r z = expiry := by
  unfold play first
  split_ifs with h
  · exact Or.inl h.exists.choose_spec.1.1
  · exact Or.inr rfl

theorem times_ae (h : G.bounded B) :
    ∀ᵐ ω ∂G.sample, ∀ e ∈ G.events ω, e.1 ∈ Ioc (0 : ℝ) 1 := by
  have ht : ∀ᵐ x ∂uniform, x ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have all : ∀ᵐ ω ∂G.sample, ∀ t, G.visible ω t → (readEvent ω t).1 ∈ Ioc (0:ℝ) 1 := by
    refine ae_all_iff.mpr ?_
    rintro (i | ⟨k,j⟩)
    · by_cases hi : i ∈ G.active
      · have := (h.2.2.1 i hi).1.1
        exact ((measurePreserving_fst.comp (label_marginal h i hi)).quasiMeasurePreserving.ae
          ht).mono fun _ hx _ => hx
      · exact Filter.Eventually.of_forall fun _ h' => (hi h').elim
    · have := band_finite h k
      let ν := G.ν.restrict (band k)
      have hm := measurePreserving_fst.comp ((measurePreserving_eval_infinitePi
        (fun _ : ℕ => uniform.prod (normalize ν)) j).comp
          (measurePreserving_snd.comp (batch_marginal h k)))
      exact (hm.quasiMeasurePreserving.ae ht).mono fun _ hx _ => hx
  filter_upwards [all] with ω hω e he
  obtain ⟨t,ht',rfl⟩ := mem_events.mp he
  exact hω t ht'

theorem measurable_score (G : Game) : Measurable G.score := by
  unfold score amount elapsed ind
  exact (measurable_snd.snd.add (measurable_const.mul (measurable_const.min measurable_fst))).add
    (measurable_const.mul (Measurable.ite (measurableSet_singleton _) measurable_const
      measurable_const))

theorem score_expiry (G : Game) : G.score expiry = G.J + G.bonus := by
  norm_num [score,amount,elapsed,ind,expiry]

theorem score_bounds_ae (h : G.bounded B) (r : Policy) :
    ∀ᵐ z ∂uniform.prod G.sample,
    |G.score (G.play r z)| ≤ B + G.J + |G.bonus| := by
  have := sample_prob h
  have ha : ∀ᵐ ω ∂G.sample, ∀ e ∈ G.events ω, 0 ≤ amount e :=
    amounts_ae h (p := fun x => 0 ≤ x) le_rfl (fun i hi => (h.2.2.1 i hi).1.2.1)
      (h.2.2.2.1.mono fun _ hx => hx.1)
  have he := (measurePreserving_snd (μ := uniform) (ν := G.sample)).quasiMeasurePreserving
  filter_upwards [he.ae ha, he.ae (amounts_bounded h), he.ae (times_ae h)] with z hl hu ht
  rcases G.play_mem_or_expiry r z with hp | hp
  · have hs : elapsed (G.play r z) ∈ Icc (0:ℝ) 1 :=
      ⟨le_min zero_le_one (ht _ hp).1.le,min_le_left _ _⟩
    have hm := mul_le_of_le_one_right h.2.1 hs.2
    have hpos := add_nonneg (hl _ hp) (mul_nonneg h.2.1 hs.1)
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg hpos]
      exact add_le_add (hu _ hp) hm
    · unfold ind
      split <;> simp
  · rw [hp,score_expiry]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_of_nonneg h.2.1]
    exact le_add_of_nonneg_left h.1



theorem integrable_score (h : G.bounded B) (hr : G.Legal r) :
    Integrable (fun z => G.score (G.play r z)) (uniform.prod G.sample) := by
  have := sample_prob h
  refine Integrable.of_bound (G.measurable_score.comp hr.1).aestronglyMeasurable
    (B + G.J + |G.bonus|) ?_
  simpa only [Real.norm_eq_abs] using score_bounds_ae h r

theorem value_upper (h : G.bounded B) (hr : G.Legal r) :
    G.value r ≤ B + G.J + |G.bonus| := by
  have := sample_prob h
  have he := integral_mono_ae (integrable_score h hr)
    (integrable_const (B + G.J + |G.bonus|))
    ((score_bounds_ae h r).mono fun _ hz => (le_abs_self _).trans hz)
  simpa [value] using he

theorem value_le_V (h : G.bounded B) (hr : G.Legal r) : G.value r ≤ G.V := by
  refine le_csSup ⟨B+G.J+|G.bonus|,?_⟩ ⟨r,hr,rfl⟩
  rintro _ ⟨q,hq,rfl⟩
  exact value_upper h hq

def wait : Policy := fun _ _ _ => False

theorem wait_play (G : Game) (z : ℝ × Sample) : G.play wait z = expiry := by
  simp [play,first,eligible,wait,firstIn,ExistsUnique]

theorem wait_legal (G : Game) : G.Legal wait := by
  refine legal_of_decisions ?_ ?_
  · intro e _
    simp [candidates,eligible,wait]
  · exact Filter.Eventually.of_forall fun _ ⟨_,_,h⟩ => h.elim

theorem wait_value (h : G.bounded B) : G.value wait = G.J + G.bonus := by
  have := sample_prob h
  simp [value,wait_play,score_expiry]

theorem wait_le_V (h : G.bounded B) : G.J + G.bonus ≤ G.V :=
  (wait_value h).symm.le.trans (value_le_V h G.wait_legal)

theorem V_upper (h : G.bounded B) : G.V ≤ B + G.J + |G.bonus| := by
  refine csSup_le ⟨_,wait,G.wait_legal,rfl⟩ ?_
  rintro _ ⟨r,hr,rfl⟩
  exact value_upper h hr


end Sharp.Game
