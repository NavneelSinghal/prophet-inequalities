module

public import ProphetSecretary.Proofs.Games.CutRestore
public import ProphetSecretary.Proofs.Games.CutTail
public import ProphetSecretary.Proofs.Games.CutPolicy

/-! Simulate the full game at a fixed realization of the missing observations.
The player waits for expiry if the first selection was simulated. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Cut
open Game
variable {G : Game} {B : ℝ}

def restored (m : ℕ) (q : Sample) (e : Event) : Event :=
  if source e = 0 then e else
    (e.1,source e,unround m (amount e) (q.1 (source e - 1)).2)

theorem restored_time (m : ℕ) (q : Sample) (e : Event) : (restored m q e).1 = e.1 := by
  unfold restored
  split <;> rfl

theorem restored_pos (m : ℕ) (q : Sample) {e : Event} (he : 0 < amount e) :
    restored m q e = e := by
  simp only [restored,unround,ite_eq_right he.ne']
  simp [source,amount]

def missing (m : ℕ) (q : Sample) : Set (ℝ × ℝ) :=
  {p | ∃ k, ¬ (0 < k ∧ k ≤ m+1) ∧ p ∈ cloud (q.2 k)}

def extra (G : Game) (m : ℕ) (q : Sample) : Set Event :=
  (fun i => ((q.1 i).1,i+1,(q.1 i).2)) '' {i ∈ G.active | m ≤ i} ∪
  (fun p : ℝ × ℝ => (p.1,0,p.2)) '' missing m q

def view (G : Game) (m : ℕ) (q : Sample) (E : Set Event) :=
  restored m q '' E ∪ extra G m q

def expand (m : ℕ) (q w : Sample) : Sample :=
  ((restore m (w,q)).1, fun n =>
    if n%2 = 0 then w.2 (n/2)
    else batchMissing m q (n/2))
where
  batchMissing (m : ℕ) (q : Sample) (k : ℕ) :=
    if 0 < k ∧ k ≤ m+1 then emptyBatch (q.2 k) else q.2 k

theorem expand_meas (m : ℕ) (q : Sample) : Measurable (expand m q) := by
  refine Measurable.prodMk ((restore_meas m).comp
    (measurable_id.prodMk measurable_const)).fst (Measurable.of_eval fun n => ?_)
  split_ifs <;> fun_prop

theorem expand_stream (m : ℕ) (q w : Sample) :
    stream (expand m q w) = stream w ∪ missing m q := by
  ext p
  constructor
  · intro hp
    obtain ⟨n,hn⟩ := mem_iUnion.mp hp
    simp only [expand,expand.batchMissing] at hn
    split_ifs at hn with h hk
    · exact Or.inl (mem_iUnion.mpr ⟨_,hn⟩)
    · simp [emptyBatch,cloud] at hn
    · exact Or.inr ⟨_,hk,hn⟩
  · rintro (hp|⟨k,hk,hp⟩)
    · obtain ⟨k,hk⟩ := mem_iUnion.mp hp
      refine mem_iUnion.mpr ⟨2*k,?_⟩
      simpa [expand] using hk
    · refine mem_iUnion.mpr ⟨2*k+1,?_⟩
      simp only [expand,expand.batchMissing,ite_eq_right (show (2*k+1)%2 ≠ 0 by omega),
        show (2*k+1)/2 = k by omega,ite_eq_right hk]
      exact hp

theorem view_events (G : Game) (m : ℕ) (q w : Sample) :
    view G m q ((cut G m).events w) = G.events (expand m q w) := by
  change _ = _ ∪ (fun p : ℝ × ℝ => (p.1,0,p.2)) '' stream (expand m q w)
  rw [expand_stream]
  ext e
  constructor
  · rintro (⟨_,(⟨i,hi,rfl⟩|⟨p,hp,rfl⟩),rfl⟩|(⟨i,hi,rfl⟩|⟨p,hp,rfl⟩))
    · have hlt : i < m := hi.2
      exact Or.inl ⟨i,hi.1,by simp [expand,restore,restored,source,amount,hlt]⟩
    · exact Or.inr ⟨p,Or.inl hp,rfl⟩
    · exact Or.inl ⟨i,hi.1,by simp [expand,restore,not_lt.mpr hi.2]⟩
    · exact Or.inr ⟨p,Or.inr hp,rfl⟩
  · rintro (⟨i,hi,rfl⟩|⟨p,(hp|hp),rfl⟩)
    · by_cases hlt : i < m
      · exact Or.inl ⟨_,Or.inl ⟨i,⟨hi,hlt⟩,rfl⟩,by simp [expand,restore,restored,source,amount,hlt]⟩
      · exact Or.inr (Or.inl ⟨i,⟨hi,le_of_not_gt hlt⟩,by simp [expand,restore,hlt]⟩)
    · exact Or.inl ⟨_,Or.inr ⟨p,hp,rfl⟩,rfl⟩
    · exact Or.inr (Or.inr ⟨p,hp,rfl⟩)


def simulate (G : Game) (m : ℕ) (q : Sample) (r : Policy) : Policy :=
  fun u E e => 0 < amount e ∧
    earliest r u (restored m q '' E ∪ {a ∈ extra G m q | a.1 < e.1}) e

theorem mem_simulate (G : Game) (m : ℕ) (q : Sample) (r : Policy) (u : ℝ)
    (E : Set Event) (e : Event) :
    e ∈ eligible (simulate G m q r) u E ↔ e ∈ E ∧ 0 < amount e ∧
      e ∈ eligible (earliest r) u (view G m q E) := by
  have he : restored m q '' {b ∈ E | b.1 < e.1} ∪ {a ∈ extra G m q | a.1 < e.1} =
      {b ∈ view G m q E | b.1 < e.1} := by
    ext b
    constructor
    · rintro (⟨a,⟨ha,ht⟩,rfl⟩|⟨ha,ht⟩)
      · exact ⟨Or.inl ⟨a,ha,rfl⟩,by rwa [restored_time]⟩
      · exact ⟨Or.inr ha,ht⟩
    · rintro ⟨(⟨a,ha,rfl⟩|ha),ht⟩
      · exact Or.inl ⟨a,⟨ha,by rwa [restored_time] at ht⟩,rfl⟩
      · exact Or.inr ⟨ha,ht⟩
  simp only [eligible,simulate,mem_ofPred_eq,he]
  exact ⟨fun h => ⟨h.1,h.2.1,Or.inl ⟨e,h.1,restored_pos m q h.2.1⟩,h.2.2⟩,
    fun h => ⟨h.1,h.2.1,h.2.2.2⟩⟩

theorem legal_simulate (m : ℕ) (q : Sample) {r : Policy} (hr : G.Legal r) :
    (cut G m).Legal (simulate G m q r) := by
  refine legal_of_decisions ?_ (.of_forall fun z hn => ?_)
  · intro e he
    simp only [candidates,mem_simulate,view_events,ofPred_and]
    refine MeasurableSet.inter (measurable_snd ((cut G m).measurable_event he))
      (MeasurableSet.inter ((he.comp measurable_snd).snd.snd measurableSet_Ioi) ?_)
    exact measurable_candidates_comp (legal_earliest (G:=G) (H:=G) rfl hr)
      (measurable_id.prodMap (expand_meas m q)) (he.comp measurable_snd)
  · obtain ⟨e,he⟩ := hn
    refine ⟨e,he,fun b hb => ?_⟩
    have hu := (mem_earliest _ _ _ _).mp ((mem_simulate _ _ _ _ _ _ _).mp he).2.2
    have hv := (mem_earliest _ _ _ _).mp ((mem_simulate _ _ _ _ _ _ _).mp hb).2.2
    exact hu.2 b hv.1

theorem restore_events (h : G.bounded B) (m : ℕ) :
    ∀ᵐ w ∂(cut G m).sample, ∀ q : Sample,
      view G m q ((cut G m).events w) = G.events (restore m (w,q)) := by
  have ht : ∀ᵐ w ∂(cut G m).sample, ∀ k, ¬ (0 < k ∧ k ≤ m+1) → (w.2 k).1 = 0 := by
    refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun hk => ?_
    have hp := batch_marginal (bounded h m) k
    simp only [batches,band_eq,ite_eq_right hk] at hp
    exact hp.quasiMeasurePreserving.ae Clocks.zero_count
  filter_upwards [ht] with w hw
  intro q
  rw [view_events,events,events,expand_stream]
  have hs : stream w ∪ missing m q = stream (restore m (w,q)) := by
    ext p
    constructor
    · rintro (hp|⟨k,hk,hp⟩)
      · obtain ⟨k,hk⟩ := mem_iUnion.mp hp
        by_cases hh : 0 < k ∧ k ≤ m+1
        · exact mem_iUnion.mpr ⟨k,by simpa only [restore,ite_eq_left hh] using hk⟩
        · simp [cloud,hw k hh] at hk
      · exact mem_iUnion.mpr ⟨k,by simpa only [restore,ite_eq_right hk] using hp⟩
    · intro hp
      obtain ⟨k,hk⟩ := mem_iUnion.mp hp
      simp only [restore] at hk
      split_ifs at hk with hh
      · exact Or.inl (mem_iUnion.mpr ⟨k,hk⟩)
      · exact Or.inr ⟨k,hh,hk⟩
  rw [hs]
  rfl


theorem retained (m : ℕ) {w q : Sample}
    (hq : ∀ i < m, (q.1 i).2 ≤ cutoff m)
    (hu : ∀ i ∈ G.active, ((restore m (w,q)).1 i).2 ≤ B)
    (hk : ∀ k, ∀ p ∈ cloud ((restore m (w,q)).2 k), p.2 ∈ band k)
    {e : Event} (he : e ∈ G.events (restore m (w,q)))
    (ha : cutoff m + tail G m (restore m (w,q)) < amount e) :
    e ∈ (cut G m).events w := by
  have ht := (le_add_of_nonneg_right (tail_nonneg _ _ _)).trans_lt ha
  rcases he with ⟨i,hi,rfl⟩|⟨p,hp,rfl⟩
  · have hl : i < m := by
      by_contra! h
      exact (not_lt.mpr ((le_tail hu hi h).trans (le_add_of_nonneg_left (cutoff_pos m).le))) ha
    simp only [amount,restore,ite_eq_left hl,unround] at ht
    have hz : (w.1 i).2 ≠ 0 := by
      intro hz
      rw [ite_eq_left hz] at ht
      exact (hq i hl).not_gt ht
    exact Or.inl ⟨i,⟨hi,hl⟩,by simp only [restore,ite_eq_left hl,unround,ite_eq_right hz]⟩
  · obtain ⟨k,hh⟩ := mem_iUnion.mp hp
    have hc := (mem_band_gt (hk k p hh) m).mp ht
    simp only [restore,ite_eq_left hc] at hh
    exact Or.inr ⟨p,mem_iUnion.mpr ⟨k,hh⟩,rfl⟩

theorem simulate_score (h : G.bounded B) (hb : G.bonus = 0) (m : ℕ)
    (q w : Sample) (r : Policy) (u : ℝ)
    (hv : view G m q ((cut G m).events w) = G.events (restore m (w,q)))
    (hi : (G.events (restore m (w,q))).InjOn Prod.fst)
    (hw : ((cut G m).events w).InjOn Prod.fst)
    (hq : ∀ i < m, (q.1 i).2 ≤ cutoff m)
    (hu : ∀ i ∈ G.active, ((restore m (w,q)).1 i).2 ≤ B)
    (hk : ∀ k, ∀ p ∈ cloud ((restore m (w,q)).2 k), p.2 ∈ band k) :
    G.score (G.play r (u,restore m (w,q))) - tail G m (restore m (w,q)) ≤
      (cut G m).score ((cut G m).play (simulate G m q r) (u,w)) + cutoff m := by
  let T := eligible r u (G.events (restore m (w,q)))
  let A := eligible (simulate G m q r) u ((cut G m).events w)
  have he (e : Event) : e ∈ A ↔ e ∈ (cut G m).events w ∧ 0 < amount e ∧ firstIn T e := by
    unfold A T
    rw [mem_simulate,hv,mem_earliest]
  change G.score (first T) - _ ≤ G.score (first A) + _
  have hn := tail_nonneg G m (restore m (w,q))
  have hc := cutoff_pos m
  by_cases ha : A.Nonempty
  · obtain ⟨e,he'⟩ := ha
    have ht := ((he e).mp he').2.2
    have hf : firstIn A e := ⟨he',fun b hb => ht.2 b ((he b).mp hb).2.2.1⟩
    rw [Slots.first_eq_of_inj (hi.mono (show T ⊆ _ from fun _ hx => hx.1)) ht,
      Slots.first_eq_of_inj (hw.mono (show A ⊆ _ from fun _ hx => hx.1)) hf]
    exact (sub_le_self _ hn).trans (le_add_of_nonneg_right hc.le)
  · have hf : first A = expiry := by
      exact dite_eq_right (show ¬ ∃! a, firstIn A a from fun ⟨a,ha',_⟩ => ha ⟨a,ha'.1⟩)
    have ht : amount (first T) ≤ cutoff m + tail G m (restore m (w,q)) := by
      by_contra! ht
      have ht' : firstIn T (first T) := by
        unfold first
        split_ifs with hT
        · exact hT.exists.choose_spec
        · rw [first,dite_eq_right hT] at ht
          exact ((add_nonneg hc.le hn).not_gt ht).elim
      exact ha ⟨_,(he _).mpr ⟨retained m hq hu hk ht'.1.1 ht,
        (add_nonneg hc.le hn).trans_lt ht,ht'⟩⟩
    have hJ := mul_le_of_le_one_right h.2.1 (show elapsed (first T) ≤ 1 from min_le_left _ _)
    rw [hf]
    simp only [score,hb,zero_mul,add_zero,show elapsed expiry = 1 by norm_num [elapsed,expiry],
      mul_one,show amount expiry = 0 from rfl,zero_add]
    linarith only [ht,hJ]


theorem le_cut (h : G.bounded B) (hb : G.bonus = 0) (m : ℕ) :
    G.V ≤ (cut G m).V + cutoff m + ∫ w, tail G m w ∂G.sample := by
  let F := cut G m
  have hF := bounded h m
  have := sample_prob h
  have hprob : IsProbabilityMeasure F.sample := sample_prob hF
  have := noise_prob h m
  have mp : MeasurePreserving
      (fun p : Sample × ℝ × Sample => (p.2.1,restore m (p.2.2,p.1)))
      ((noise G m).prod (uniform.prod F.sample)) (uniform.prod G.sample) :=
    (((MeasurePreserving.id uniform).prod (restore_map h m)).comp
      (measurePreserving_prodAssoc uniform F.sample (noise G m))).comp
        Measure.measurePreserving_swap
  have ms := (measurePreserving_snd (μ := uniform) (ν := G.sample))
  have mt := ms.comp mp
  have mw := (measurePreserving_snd (μ := uniform) (ν := F.sample))
  refine csSup_le ⟨_,wait,G.wait_legal,rfl⟩ ?_
  rintro _ ⟨r,hr,rfl⟩
  let f := fun z => G.score (G.play r z) - tail G m z.2
  have hm : Measurable f := (G.measurable_score.comp hr.1).sub
    ((tail_meas G m).comp measurable_snd)
  have hi := integrable_score h hr
  have ht := ms.integrable_comp_of_integrable (tail_int h m)
  have hf : Integrable f (uniform.prod G.sample) := hi.sub ht
  let g := fun p : Sample × ℝ × Sample => f (p.2.1,restore m (p.2.2,p.1))
  have hg : Integrable g ((noise G m).prod (uniform.prod F.sample)) :=
    mp.integrable_comp_of_integrable hf
  have he : (∫ p, g p ∂(noise G m).prod (uniform.prod F.sample)) =
      G.value r - ∫ w, tail G m w ∂G.sample := by
    refine (integral_pull mp hm).trans ?_
    exact (integral_sub hi ht).trans (congrArg (G.value r - ·) (integral_pull ms (tail_meas G m)))
  rw [← sub_le_iff_le_add,← he, integral_prod g hg]
  have hc : (∫ _ : Sample, F.V + cutoff m ∂noise G m) = F.V + cutoff m := by
    rw [integral_const,probReal_univ,one_smul]
  refine le_trans (integral_mono_ae hg.integral_prod_left (integrable_const _) ?_) hc.le
  filter_upwards [noise_small h m,hg.prod_right_ae,
    Measure.ae_ae_of_ae_prod (mt.quasiMeasurePreserving.ae (times_distinct h)),
    Measure.ae_ae_of_ae_prod (mt.quasiMeasurePreserving.ae (labels_bounded h)),
    Measure.ae_ae_of_ae_prod (mt.quasiMeasurePreserving.ae (cloud_band h))] with q hq hgi hd hu hk
  have hl := legal_simulate m q hr
  have hs := integrable_score hF hl
  change (∫ z, g (q,z) ∂uniform.prod F.sample) ≤ F.V + cutoff m
  refine le_trans ?_ (add_le_add (value_le_V hF hl) le_rfl)
  let a := fun z => F.score (F.play (simulate G m q r) z)
  have ha : Integrable a (uniform.prod F.sample) := hs
  have hv : (∫ z, a z + cutoff m ∂uniform.prod F.sample) =
      F.value (simulate G m q r) + cutoff m := by
    rw [integral_add ha (integrable_const _),integral_const,probReal_univ,one_smul]
    rfl
  refine le_trans (integral_mono_ae hgi (ha.add (integrable_const _)) ?_) hv.le
  filter_upwards [hd,hu,hk,mw.quasiMeasurePreserving.ae (restore_events h m),
    mw.quasiMeasurePreserving.ae (times_distinct hF)] with z hd' hu' hk' hv' hw
  exact simulate_score h hb m q z.2 r z.1 (hv' q) hd' hw hq hu' hk'

end Sharp.PS.Cut
