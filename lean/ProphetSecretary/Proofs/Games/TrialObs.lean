module

public import ProphetSecretary.Proofs.Games.Trial
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Trial
open Flow Next Game
variable {G : Game} {B K s : ℝ} {S : State} {p f : Field}

section
variable {Ω : Type} [MeasurableSpace Ω] {w : Ω → Sample} {t : Ω → ℝ}

theorem seen_meas (G : Game) (S : State) (hw : Measurable w) (ht : Measurable t) :
    Measurable fun z => seen S (G.events (w z)) (t z) := by
  refine measurable_to_countable fun a => ?_
  have he (z : Ω) (i : ℕ) :
      i ∈ seen S (G.events (w z)) (t z) ↔ i ∈ S ∧
        ∀ k, G.visible (w z) k → (readEvent (w z) k).1 < t z →
          source (readEvent (w z) k) ≠ i+1 := by
    rw [seen,Finset.mem_filter]
    refine and_congr_right fun _ => ⟨fun h k hk => h _ (Game.mem_events.mpr ⟨k,hk,rfl⟩),?_⟩
    intro h e he
    obtain ⟨k,hk,rfl⟩ := Game.mem_events.mp he
    exact h k hk
  change MeasurableSet {z | seen S (G.events (w z)) (t z) = _}
  simp_rw [Finset.ext_iff,he]
  refine measurableSet_setOfPred.mpr (Measurable.forall fun i => Measurable.iff
    (Measurable.and measurable_const (Measurable.forall fun k => ?_)) measurable_const)
  have hk := (measurable_readEvent k).comp hw
  exact (measurableSet_setOfPred.mp (hw (G.measurable_visible k))).imp
    ((measurableSet_setOfPred.mp (measurableSet_lt hk.fst ht)).imp
      (measurableSet_setOfPred.mp (measurableSet_eq_fun hk.snd.fst measurable_const)).not)

theorem field_meas {a : Ω → State} (hp : ∀ S, Measurable (p S))
    (ha : Measurable a) (ht : Measurable t) : Measurable fun z => p (a z) (t z) :=
  (measurable_from_prod_countable_right (f:=Function.uncurry p) hp).comp (ha.prodMk ht)

theorem reward_meas (G : Game) (S : State) (s : ℝ)
    (hp : ∀ S, Measurable (p S)) (hf : ∀ S, Measurable (f S))
    (hw : Measurable w) (ht : Measurable t) :
    Measurable fun z => reward p f S s (G.events (w z)) (t z) := by
  have he (z : Ω) :
      alive p S s (G.events (w z)) (t z) ↔
      ∀ k, G.visible (w z) k → (readEvent (w z) k).1 < t z →
        amount (readEvent (w z) k) ≤ p (drop (seen S (G.events (w z))
          (readEvent (w z) k).1) (source (readEvent (w z) k))) (s*(1-(readEvent (w z) k).1)) := by
    refine ⟨fun h k hk => h _ (mem_events.mpr ⟨k,hk,rfl⟩),?_⟩
    intro h e he
    obtain ⟨k,hk,rfl⟩ := mem_events.mp he
    exact h k hk
  unfold reward
  refine Measurable.ite ?_ (field_meas hf (seen_meas G S hw ht)
    (measurable_const.mul (measurable_const.sub ht))) measurable_const
  simp_rw [he]
  refine measurableSet_setOfPred.mpr (Measurable.forall fun k => ?_)
  have hk := (measurable_readEvent k).comp hw
  have hd := (measurable_of_countable (Function.uncurry drop)).comp
    ((seen_meas G S hw hk.fst).prodMk hk.snd.fst)
  exact (measurableSet_setOfPred.mp (hw (G.measurable_visible k))).imp
    ((measurableSet_setOfPred.mp (measurableSet_lt hk.fst ht)).imp
      (measurableSet_setOfPred.mp (measurableSet_le hk.snd.snd
        (field_meas hp hd (measurable_const.mul (measurable_const.sub hk.fst))))))

theorem past_meas (G : Game) (hw : Measurable w) (ht : Measurable t) :
    MeasurableSet {z | ∃ e ∈ G.events (w z), e.1 < t z} := by
  have he (z : Ω) : (∃ e ∈ G.events (w z), e.1 < t z) ↔
      ∃ k, G.visible (w z) k ∧ (readEvent (w z) k).1 < t z := by
    simp only [mem_events]
    grind
  simp_rw [he]
  exact measurableSet_setOfPred.mpr (Measurable.exists fun k =>
    (measurableSet_setOfPred.mp (hw (G.measurable_visible k))).and
      (measurableSet_setOfPred.mp (measurableSet_lt ((measurable_readEvent k).comp hw).fst ht)))

end

theorem obs_late (G : Game) (S : State) (s : ℝ)
    (hp : ∀ S, Measurable (p S)) (hf : ∀ S, Measurable (f S)) :
    Measurable (fun w : Draw => late p f S s (offers G w)) := by
  simp_rw [← events_encode,late]
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  have hw : Measurable (fun z : Draw × ℝ => encode z.1) :=
    measurable_encode.comp measurable_fst
  exact (Measurable.ite (past_meas G hw measurable_snd)
    (reward_meas G S s hp hf hw measurable_snd) measurable_const).stronglyMeasurable

theorem obs_test (G : Game) (S : State) (s : ℝ)
    (hp : ∀ S, Measurable (p S)) (hf : ∀ S, Measurable (f S)) :
    Measurable (fun w : Draw => test p f S s (offers G w)) := by
  simp_rw [← events_encode,test]
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  exact (reward_meas G S s hp hf (measurable_encode.comp measurable_fst)
    measurable_snd).stronglyMeasurable

theorem rem_mem (hs : s ∈ Ioc (0:ℝ) 1) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    s*(1-t) ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg hs.1.le (sub_nonneg.mpr ht.2),
    (mul_le_of_le_one_right hs.1.le (sub_le_self 1 ht.1.le)).trans hs.2⟩

theorem reward_bound (p : Field) (S : State) (hs : s ∈ Ioc (0:ℝ) 1)
    (hk : ∀ S, ∀ t ∈ Icc (0:ℝ) 1, |f S t| ≤ K) (E : Set Event)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : |reward p f S s E t| ≤ K := by
  have h := hk (seen S E t) _ (rem_mem hs ht)
  unfold reward
  split
  · exact h
  · simpa only [abs_zero] using (abs_nonneg _).trans h

theorem late_bound (p : Field) (S : State) (hs : s ∈ Ioc (0:ℝ) 1)
    (hk : ∀ S, ∀ t ∈ Icc (0:ℝ) 1, |f S t| ≤ K) (E : Set Event) :
    |late p f S s E| ≤ K := by
  unfold late
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (μ:=uniform) (C:=K) ?_).trans (by simp)
  filter_upwards [show ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 from
    ae_restrict_mem measurableSet_Ioc] with t ht
  have h := reward_bound p S hs hk E ht
  rw [Real.norm_eq_abs]
  split
  · exact h
  · simpa only [abs_zero] using (abs_nonneg _).trans h

theorem test_bound (p : Field) (S : State) (hs : s ∈ Ioc (0:ℝ) 1)
    (hk : ∀ S, ∀ t ∈ Icc (0:ℝ) 1, |f S t| ≤ K) (E : Set Event) :
    |test p f S s E| ≤ K := by
  unfold test
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (μ:=uniform) (C:=K) ?_).trans (by simp)
  filter_upwards [show ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 from
    ae_restrict_mem measurableSet_Ioc] with t ht
  exact (Real.norm_eq_abs _).le.trans (reward_bound p S hs hk E ht)

end Sharp.PS.Trial
