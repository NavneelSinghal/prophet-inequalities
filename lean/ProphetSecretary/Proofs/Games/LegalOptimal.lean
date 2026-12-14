module

public import ProphetSecretary.Proofs.Games.NoTies

/-! Legality of the threshold rule in ps/at.tex, Lemma lem:slope.
Up to any time strictly before expiry, waiting gives a positive lower
bound on prices. Local finiteness therefore suffices to find a first stop. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical Sharp.Cloud

namespace Sharp.Game

variable {G : Game} {B : ℝ}

/-- The rejection price is measurable even on arrays with clock ties. -/
theorem measurable_price
    (hm : Measurable (fun z : (ℕ → Prop) × ℝ =>
      G.v {i ∈ G.active | z.1 i} (max 0 (min 1 z.2))))
    {e : Sample → Event} (he : Measurable e) :
    Measurable (fun w => G.price {b ∈ G.events w | b.1 < (e w).1} (e w)) := by
  have hp : Measurable (fun w i => i+1 ≠ source (e w) ∧ (e w).1 ≤ (w.1 i).1) := by
    refine Measurable.of_eval fun i => ?_
    have hj : Measurable (fun w => i+1 = source (e w)) :=
      measurableSet_setOfPred.mp (measurableSet_eq_fun measurable_const he.snd.fst)
    exact hj.not.and (measurableSet_setOfPred.mp
      (measurableSet_le he.fst ((measurable_pi_apply i).comp measurable_fst).fst))
  have hr : Measurable (fun w => 1 - (e w).1) := measurable_const.sub he.fst
  simp_rw [price_eq_trial]
  simpa only [Function.comp_def,trialPrice] using hm.comp (hp.prodMk hr)

theorem wait_le_price (h : G.bounded B) (hb : G.bonus = 0) (E : Set Event) (e : Event) :
    remaining e * G.J ≤ G.price E e := by
  have hr : remaining e ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have hw := wait_le_V (bounded_subset h
    {i ∈ G.active | i+1 ≠ source e ∧ ∀ b ∈ E, source b ≠ i+1} hr)
  change remaining e * G.J + G.bonus ≤ G.price E e at hw
  rwa [hb,add_zero] at hw

theorem finite_optimal_before (h : G.bounded B) (hb : G.bonus = 0) (hJ : 0 < G.J) :
    ∀ᵐ w ∂G.sample, ∀ u t : ℝ, t < 1 →
      {e ∈ eligible G.optimal u (G.events w) | e.1 ≤ t}.Finite := by
  filter_upwards [locally_finite h,times_ae h] with w hf ht u t hlt
  have hx : 0 < (1-t) * G.J := mul_pos (sub_pos.mpr hlt) hJ
  refine (hf _ (half_pos hx)).subset ?_
  rintro e ⟨⟨he,hp⟩,het⟩
  have hr : 1-t ≤ remaining e :=
    le_max_of_le_right (le_min (sub_le_self 1 ((ht _ he).1.le.trans het))
      (sub_le_sub_left het _))
  refine ⟨he,(half_lt_self hx).trans ?_⟩
  exact (mul_le_mul_of_nonneg_right hr hJ.le).trans_lt
    ((wait_le_price h hb {b ∈ G.events w | b.1 < e.1} e).trans_lt hp)

theorem legal_optimal (h : G.bounded B) (hb : G.bonus = 0) (hJ : 0 < G.J)
    (hm : Measurable (fun z : (ℕ → Prop) × ℝ =>
      G.v {i ∈ G.active | z.1 i} (max 0 (min 1 z.2)))) :
    G.Legal G.optimal := by
  have := sample_prob h
  apply legal_of_decisions
  · intro e he
    exact (measurable_snd (G.measurable_event he)).inter
      (measurableSet_lt ((measurable_price hm he).comp measurable_snd)
        (he.snd.snd.comp measurable_snd))
  · have mp := (measurePreserving_snd (μ := uniform) (ν := G.sample)).quasiMeasurePreserving
    filter_upwards [mp.ae (finite_optimal_before h hb hJ),mp.ae (times_ae h)] with z hf ht hn
    by_cases ha : ∃ a ∈ G.candidates G.optimal z, a.1 < 1
    · obtain ⟨a,ha,hat⟩ := ha
      obtain ⟨e,⟨he,het⟩,hmin⟩ := exists_min_image _ Prod.fst (hf z.1 a.1 hat)
        ⟨a,ha,le_rfl⟩
      refine ⟨e,he,fun b hb => ?_⟩
      rcases le_total b.1 a.1 with hba|hab
      · exact hmin b ⟨hb,hba⟩
      · exact het.trans hab
    · obtain ⟨a,he⟩ := hn
      exact ⟨a,he,fun b hb => (ht _ he.1).2.trans (le_of_not_gt fun hlt => ha ⟨b,hb,hlt⟩)⟩

end Sharp.Game
