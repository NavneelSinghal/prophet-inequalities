module

public import ProphetSecretary.Proofs.Games.Pending
public import ProphetSecretary.Proofs.Games.Refresh

/-! Absence of ties in ps/at.tex, Lemma lem:slope. For a fixed mark and fixed
other label clocks, at most one arrival time can give equality. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical Sharp.Cloud

namespace Sharp.Game

variable {G : Game} {B : ℝ}

/-- The trial excludes its source. Other labels arriving simultaneously
are still pending because the observed history uses a strict inequality. -/
def trialPrice (G : Game) (j : ℕ) (w : ℕ → ℝ × ℝ) (t : ℝ) :=
  G.v {i ∈ G.active | i+1 ≠ j ∧ t ≤ (w i).1} (max 0 (min 1 (1-t)))

theorem price_eq_trial (G : Game) (w : Sample) (e : Event) :
    G.price {b ∈ G.events w | b.1 < e.1} e = G.trialPrice (source e) w.1 e.1 := by
  unfold price trialPrice remaining
  congr 1
  ext i
  constructor
  · rintro ⟨hi,hj,hh⟩
    exact ⟨hi,hj,le_of_not_gt fun ht => hh _ ⟨Or.inl ⟨i,hi,rfl⟩,ht⟩ rfl⟩
  · rintro ⟨hi,hj,ht⟩
    refine ⟨hi,hj,?_⟩
    rintro _ ⟨⟨k,hk,rfl⟩|⟨p,hp,rfl⟩,hb⟩ he
    · have hki : k = i := Nat.succ.inj he
      subst k
      exact ht.not_gt hb
    · exact Nat.succ_ne_zero i he.symm

namespace NoTies

variable (h : G.bounded B)
  (hstrict : ∀ S ⊆ G.active, StrictMonoOn (G.v S) (Ioc 0 1))
  (hm : Measurable (fun z : (ℕ → Prop) × ℝ =>
    G.v {i ∈ G.active | z.1 i} (max 0 (min 1 z.2))))

include hm in
theorem trial_meas {Ω : Type} [MeasurableSpace Ω] {w : Ω → ℕ → ℝ × ℝ} {t : Ω → ℝ}
    (j : ℕ) (hw : Measurable w) (ht : Measurable t) :
    Measurable (fun a => G.trialPrice j (w a) (t a)) := by
  have hp : Measurable (fun a i => i+1 ≠ j ∧ t a ≤ (w a i).1) := by
    refine Measurable.of_eval fun i => Measurable.and measurable_const ?_
    exact measurableSet_setOfPred.mp (measurableSet_le ht ((measurable_pi_apply i).comp hw).fst)
  have hr : Measurable (fun a => 1 - t a) := measurable_const.sub ht
  simpa only [Function.comp_def,trialPrice] using hm.comp (hp.prodMk hr)

include h hstrict in
theorem strict (j : ℕ) (w : ℕ → ℝ × ℝ) :
    StrictAntiOn (G.trialPrice j w) (Ioo 0 1) := by
  let S := fun t => {i ∈ G.active | i+1 ≠ j ∧ t ≤ (w i).1}
  have hh (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : 1-t ∈ Ioc (0:ℝ) 1 :=
    ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1.le⟩
  have he (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : G.trialPrice j w t = G.v (S t) (1-t) := by
    rw [trialPrice,min_eq_right (hh _ ht).2,max_eq_right (hh _ ht).1.le]
  intro a ha b hb hab
  rw [he _ ha,he _ hb]
  have hsub : S b ⊆ S a := fun _ hi => ⟨hi.1,hi.2.1,hab.le.trans hi.2.2⟩
  exact (v_mono h (Ioc_subset_Icc_self (hh b hb)) hsub).trans_lt
    (hstrict (S a) (fun _ hi => hi.1) (hh b hb) (hh a ha) (sub_lt_sub_left hab _))

include h hstrict in
theorem fixed (j : ℕ) (w : ℕ → ℝ × ℝ) (x : ℝ) :
    ∀ᵐ t ∂uniform, x ≠ G.trialPrice j w t := by
  have : NullSingletonClass uniform := by unfold uniform; infer_instance
  have hs : {t ∈ Ioo 0 1 | x = G.trialPrice j w t}.Subsingleton :=
    fun _ ha _ hb => (strict h hstrict j w).injOn ha.1 hb.1 (ha.2.symm.trans hb.2)
  have ht : ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  filter_upwards [ht,uniform.ae_ne 1,hs.countable.ae_notMem uniform] with t ht he hn hx
  exact hn ⟨⟨ht.1,ht.2.lt_of_ne he⟩,hx⟩

include h hstrict hm in
theorem independent (j : ℕ) (ν : Law) [IsProbabilityMeasure ν] :
    ∀ᵐ z ∂(Measure.infinitePi G.clocks).prod (uniform.prod ν),
      z.2.2 ≠ G.trialPrice j z.1 z.2.1 := by
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_snd.snd
    (trial_meas hm j measurable_fst measurable_snd.fst)).compl).mpr ?_
  refine .of_forall fun w => ?_
  have hme : MeasurableSet {p : ℝ × ℝ | p.2 ≠ G.trialPrice j w p.1} :=
    (measurableSet_eq_fun measurable_snd (trial_meas hm j measurable_const measurable_fst)).compl
  refine (Measure.ae_prod_iff_ae_ae hme).mpr ?_
  exact (Measure.ae_ae_comm (p:=fun t x => x ≠ G.trialPrice j w t) hme).mpr
    (.of_forall fun x => fixed h hstrict j w x)

theorem updated (G : Game) (i : ℕ) (p : ℝ × ℝ) (w : ℕ → ℝ × ℝ) (t : ℝ) :
    G.trialPrice (i+1) (Function.update w i p) t = G.trialPrice (i+1) w t := by
  unfold trialPrice
  congr 1
  ext k
  by_cases hk : k = i <;> simp [hk]

include h hstrict hm in
theorem label (i : ℕ) (hi : i ∈ G.active) :
    ∀ᵐ w ∂G.sample, (w.1 i).2 ≠ G.trialPrice (i+1) w.1 (w.1 i).1 := by
  have := clocks_prob h
  have := batches_prob h
  have := sample_prob h
  have := (h.2.2.1 i hi).1.1
  have mp := (refresh_map h i).comp (PS.Slots.swap_mp G.sample (G.clocks i))
  have hs : MeasurableSet {w : Sample | (w.1 i).2 ≠ G.trialPrice (i+1) w.1 (w.1 i).1} :=
    (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst).snd
      (trial_meas hm _ measurable_fst ((measurable_pi_apply i).comp measurable_fst).fst)).compl
  rw [← mp.map_eq,ae_map_iff mp.measurable.aemeasurable hs]
  have hp : MeasurePreserving (fun z : Sample × ℝ × ℝ => (z.1.1,z.2))
      (G.sample.prod (G.clocks i)) ((Measure.infinitePi G.clocks).prod (uniform.prod (G.law i))) := by
    have hc : G.clocks i = uniform.prod (G.law i) := by simp [clocks,hi]
    rw [hc]
    exact measurePreserving_fst.prod (MeasurePreserving.id _)
  filter_upwards [hp.quasiMeasurePreserving.ae (independent h hstrict hm (i+1) (G.law i))]
    with z hz
  simpa [Function.comp_def,refresh,updated] using hz

include h hstrict hm in
theorem stream_point (k n : ℕ) :
    ∀ᵐ w ∂G.sample, ((w.2 k).2 n).2 ≠ G.trialPrice 0 w.1 ((w.2 k).2 n).1 := by
  have := clocks_prob h
  have := batches_prob h
  have := band_finite h k
  let ν := normalize (G.ν.restrict (band k))
  have hp : MeasurePreserving (fun b : Batch => b.2 n) (G.batches k) (uniform.prod ν) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => uniform.prod ν) n).comp measurePreserving_snd
  have mp := (MeasurePreserving.id (Measure.infinitePi G.clocks)).prod
    (hp.comp (measurePreserving_eval_infinitePi G.batches k))
  exact mp.quasiMeasurePreserving.ae (independent h hstrict hm 0 ν)

end NoTies

theorem no_ties (h : G.bounded B)
    (hstrict : ∀ S ⊆ G.active, StrictMonoOn (G.v S) (Ioc 0 1))
    (hm : Measurable (fun z : (ℕ → Prop) × ℝ =>
      G.v {i ∈ G.active | z.1 i} (max 0 (min 1 z.2)))) :
    ∀ᵐ ω ∂G.sample, ∀ e ∈ G.events ω,
      amount e ≠ G.price {b ∈ G.events ω | b.1 < e.1} e := by
  have hl := ae_all_iff.mpr fun i => ae_all_iff.mpr (NoTies.label h hstrict hm i)
  have hs := ae_all_iff.mpr fun k => ae_all_iff.mpr (NoTies.stream_point h hstrict hm k)
  filter_upwards [hl,hs] with w hw hp e he
  rw [price_eq_trial]
  rcases he with ⟨i,hi,rfl⟩|⟨p,hs,rfl⟩
  · exact hw i hi
  · obtain ⟨k,n,_,rfl⟩ := mem_iUnion.mp hs
    exact hp k n

end Sharp.Game
