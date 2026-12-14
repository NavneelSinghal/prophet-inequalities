module

public import ProphetSecretary.Proofs.Games.CutTime

/-! Joint measurability for a trial offer in the secretary game. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical Sharp.Cloud

namespace Sharp.Game

variable {G : Game} {B t : ℝ}

/-- The withheld label stays active because it never appears in the history. -/
theorem withheld_price (G : Game) (w : Sample) (j : ℕ) (e : Event) :
    G.price {b ∈ {b ∈ G.events w | j = 0 ∨ source b ≠ j} | b.1 < e.1} e =
      G.v {i ∈ G.active | i+1 ≠ source e ∧ (i+1 = j ∨ e.1 ≤ (w.1 i).1)} (remaining e) := by
  unfold price
  congr 1
  ext i
  constructor
  · rintro ⟨hi,hj,hh⟩
    refine ⟨hi,hj,or_iff_not_imp_left.mpr fun hne => le_of_not_gt fun ht => ?_⟩
    exact hh _ ⟨⟨Or.inl ⟨i,hi,rfl⟩,Or.inr hne⟩,ht⟩ rfl
  · rintro ⟨hi,hj,ht⟩
    refine ⟨hi,hj,?_⟩
    rintro _ ⟨⟨⟨k,hk,rfl⟩|⟨p,hp,rfl⟩,hv⟩,hb⟩ he
    · have hki : k = i := Nat.succ.inj he
      subst k
      rcases ht with ht|ht
      · exact hv.elim (fun h => Nat.succ_ne_zero i (ht.trans h)) (fun h => h ht)
      · exact ht.not_gt hb
    · exact Nat.succ_ne_zero i he.symm

private theorem measurable_withheld_price (h : G.bounded B) (hb : G.bonus = 0)
    (j : ℕ) {e : Sample → Event} (he : Measurable e) :
    Measurable (fun w => G.price
      {b ∈ {b ∈ G.events w | j = 0 ∨ source b ≠ j} | b.1 < (e w).1} (e w)) := by
  have hp : Measurable (fun w i =>
      i+1 ≠ source (e w) ∧ (i+1 = j ∨ (e w).1 ≤ (w.1 i).1)) := by
    refine Measurable.of_eval fun i => ?_
    have hj : Measurable (fun w => i+1 = source (e w)) :=
      measurableSet_setOfPred.mp (measurableSet_eq_fun measurable_const he.snd.fst)
    exact hj.not.and (Measurable.or measurable_const (measurableSet_setOfPred.mp
      (measurableSet_le he.fst ((measurable_pi_apply i).comp measurable_fst).fst)))
  have hr : Measurable (fun w => 1 - (e w).1) := measurable_const.sub he.fst
  simp_rw [withheld_price]
  simpa only [Function.comp_def,remaining] using (PS.Cut.measurable_v h hb).comp (hp.prodMk hr)

private theorem H_iff_tickets (G : Game) (j : ℕ) (t : ℝ) (w : Sample) :
    G.H j t w ↔ ∀ i : Ticket, G.visible w i → (j = 0 ∨ source (readEvent w i) ≠ j) →
      G.price {b ∈ {b ∈ G.events w | j = 0 ∨ source b ≠ j} | b.1 < (readEvent w i).1}
        (readEvent w i) < amount (readEvent w i) → t ≤ (readEvent w i).1 := by
  constructor
  · exact fun h i hi hj hp => h _ ⟨⟨mem_events.mpr ⟨i,hi,rfl⟩,hj⟩,hp⟩
  · rintro h e ⟨⟨he,hj⟩,hp⟩
    obtain ⟨i,hi,rfl⟩ := mem_events.mp he
    exact h i hi hj hp

theorem measurable_H (h : G.bounded B) (hb : G.bonus = 0) (j : ℕ) :
    Measurable (fun z : Sample × ℝ => G.H j z.2 z.1) := by
  simp_rw [H_iff_tickets]
  refine Measurable.forall fun i => ?_
  have he := measurable_readEvent i
  have hj : Measurable (fun w => source (readEvent w i) = j) :=
    measurableSet_setOfPred.mp (measurableSet_eq_fun he.snd.fst measurable_const)
  have hp := measurable_withheld_price h hb j he
  refine Measurable.imp ((measurableSet_setOfPred.mp (G.measurable_visible i)).comp
      measurable_fst) (Measurable.imp (Measurable.or measurable_const (hj.not.comp
        measurable_fst)) (Measurable.imp ?_ ?_))
  · exact measurableSet_setOfPred.mp (measurableSet_lt
      (hp.comp measurable_fst) (he.snd.snd.comp measurable_fst))
  · exact measurableSet_setOfPred.mp (measurableSet_le measurable_snd (he.fst.comp measurable_fst))

theorem W_clamp (G : Game) (j : ℕ) (w : Sample) (ht : t ∈ Icc 0 1) :
    G.W j (max 0 (min 1 t)) w = G.W j t w := by
  rw [min_eq_right ht.2,max_eq_right ht.1]

/-- Jointly measurable extension of the trial continuation value from the clock interval. -/
theorem measurable_W (h : G.bounded B) (hb : G.bonus = 0) (j : ℕ) :
    Measurable (fun z : Sample × ℝ => G.W j (max 0 (min 1 z.2)) z.1) := by
  let clock (z : Sample × ℝ) := max 0 (min 1 z.2)
  have hc : Measurable clock := measurable_const.max (measurable_const.min measurable_snd)
  have hp : Measurable (fun z i => i+1 ≠ j ∧ clock z < (z.1.1 i).1) := by
    refine Measurable.of_eval fun i => Measurable.and measurable_const ?_
    exact measurableSet_setOfPred.mp (measurableSet_lt hc
      ((measurable_pi_apply i).comp measurable_fst.fst).fst)
  have hr : Measurable (fun z => 1 - clock z) := measurable_const.sub hc
  have he (z : Sample × ℝ) : max 0 (min 1 (1 - clock z)) = 1 - clock z := by
    have hz : clock z ∈ Icc 0 1 :=
      ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
    rw [min_eq_right (sub_le_self 1 hz.1),max_eq_right (sub_nonneg.mpr hz.2)]
  have hs (z : Sample × ℝ) : (G.without j).pending z.1 (clock z) =
      {i ∈ G.active | i+1 ≠ j ∧ clock z < (z.1.1 i).1} := by
    ext i
    exact and_assoc
  change Measurable (fun z => G.W j (clock z) z.1)
  simp_rw [W,hs]
  simpa only [Function.comp_def,he] using (PS.Cut.measurable_v h hb).comp (hp.prodMk hr)

theorem W_nonneg (h : G.bounded B) (hb : G.bonus = 0) (j : ℕ) (w : Sample)
    (ht : t ∈ Icc 0 1) : 0 ≤ G.W j t w := by
  have hs : 1 - t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2,sub_le_self 1 ht.1⟩
  have hw := wait_le_V (bounded_subset h ((G.without j).pending w t) hs)
  change (1 - t) * G.J + G.bonus ≤ G.W j t w at hw
  rw [hb,add_zero] at hw
  exact (mul_nonneg hs.1 h.2.1).trans hw

end Sharp.Game
