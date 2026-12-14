module

public import ProphetSecretary.Proofs.Games.CutMaximum
public import ProphetSecretary.Proofs.Games.SlotsTransfer

/-! The player in the full game can implement a policy from the rounded
game by changing each mark before showing it to the policy. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Cut
open Game

variable {G : Game} {B : ℝ}

def showOffer (m : ℕ) (e : Event) : Event := (e.1,source e,rnd m (amount e))
def retain (m : ℕ) (e : Event) : Prop :=
  (source e = 0 ∧ cutoff m < amount e) ∨ (0 < source e ∧ source e ≤ m)
def seen (m : ℕ) (E : Set Event) := showOffer m '' {e ∈ E | retain m e}
def lift (m : ℕ) (r : Policy) : Policy :=
  fun u E e => retain m e ∧ r u (seen m E) (showOffer m e)

theorem mem_lift (m : ℕ) (r : Policy) (u : ℝ) (E : Set Event) (e : Event) :
    e ∈ eligible (lift m r) u E ↔ e ∈ E ∧ retain m e ∧
      showOffer m e ∈ eligible r u (seen m E) := by
  have he : seen m {b ∈ E | b.1 < e.1} =
      {b ∈ seen m E | b.1 < (showOffer m e).1} := by
    ext b
    constructor
    · rintro ⟨a,⟨⟨ha,ht⟩,hk⟩,rfl⟩
      exact ⟨⟨a,⟨ha,hk⟩,rfl⟩,ht⟩
    · rintro ⟨⟨a,⟨ha,hk⟩,rfl⟩,ht⟩
      exact ⟨a,⟨⟨ha,ht⟩,hk⟩,rfl⟩
  simp only [eligible,lift,mem_ofPred_eq,he]
  exact ⟨fun h => ⟨h.1,h.2.1,⟨e,⟨h.1,h.2.1⟩,rfl⟩,h.2.2⟩,fun h => ⟨h.1,h.2.1,h.2.2.2⟩⟩

def screened (m : ℕ) (w : Sample) : Sample :=
  ((out m w).1,(screenSample (Ioi (cutoff m)) w).2)

theorem seen_events (G : Game) (m : ℕ) (w : Sample) :
    seen m (G.events w) = (cut G m).events (screened m w) := by
  ext e
  constructor
  · rintro ⟨_,⟨(⟨i,hi,rfl⟩|⟨p,hp,rfl⟩),hr⟩,rfl⟩
    · have hlt : i < m := by simpa [retain,source] using hr
      exact Or.inl ⟨i,⟨hi,hlt⟩,by simp [screened,out,mark,hlt,showOffer,source,amount]⟩
    · have hgt : cutoff m < p.2 := by simpa [retain,source,amount] using hr
      exact Or.inr ⟨p,mem_screen.mpr ⟨hp,hgt⟩,by simp [showOffer,source,amount,rnd,hgt]⟩
  · rintro (⟨i,hi,rfl⟩|⟨p,hp,rfl⟩)
    · have hl : i < m := hi.2
      refine ⟨((w.1 i).1,i+1,(w.1 i).2),⟨Or.inl ⟨i,hi.1,rfl⟩,Or.inr ⟨Nat.succ_pos _,hl⟩⟩,?_⟩
      simp [showOffer,source,amount,screened,out,mark,hl]
    · have he : p ∈ stream w ∧ cutoff m < p.2 :=
        mem_screen.mp (show p ∈ stream (screenSample (Ioi (cutoff m)) w) from hp)
      refine ⟨(p.1,0,p.2),⟨Or.inr ⟨p,he.1,rfl⟩,Or.inl ⟨rfl,he.2⟩⟩,?_⟩
      simp [showOffer,source,amount,rnd,he.2]

theorem legal (h : G.bounded B) {m : ℕ} {r : Policy} (hr : (cut G m).Legal r) :
    G.Legal (lift m (earliest r)) := by
  have hs : Measurable (screened m) :=
    (out_map h m).measurable.fst.prodMk (measurable_screenSample measurableSet_Ioi).snd
  have hk : MeasurableSet {e | retain m e} :=
    ((measurable_snd.fst (measurableSet_singleton 0)).inter
      (measurable_snd.snd measurableSet_Ioi)).union
        ((measurable_snd.fst measurableSet_Ioi).inter (measurable_snd.fst measurableSet_Iic))
  have hm : Measurable (showOffer m) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk ((rnd_meas m).comp measurable_snd.snd))
  refine legal_of_decisions ?_ (.of_forall fun z hn => ?_)
  · intro e he
    simp only [candidates,mem_lift,seen_events,ofPred_and]
    refine MeasurableSet.inter (measurable_snd (G.measurable_event he))
      (MeasurableSet.inter ((he.comp measurable_snd) hk) ?_)
    exact measurable_candidates_comp (legal_earliest (G:=cut G m) (H:=cut G m) rfl hr)
      (measurable_id.prodMap hs) (hm.comp (he.comp measurable_snd))
  · obtain ⟨e,he⟩ := hn
    refine ⟨e,he,fun b hb => ?_⟩
    have hu := (mem_earliest _ _ _ _).mp ((mem_lift _ _ _ _ _).mp he).2.2
    have hv := (mem_earliest _ _ _ _).mp ((mem_lift _ _ _ _ _).mp hb).2.2
    exact hu.2 (showOffer m b) hv.1


theorem first_lift (m : ℕ) (r : Policy) (u : ℝ) (E : Set Event)
    (hi : E.InjOn Prod.fst) :
    showOffer m (first (eligible (lift m (earliest r)) u E)) =
      first (eligible r u (seen m E)) := by
  let T := eligible r u (seen m E)
  let A := eligible (lift m (earliest r)) u E
  have ha (e : Event) : e ∈ A ↔ e ∈ E ∧ retain m e ∧ firstIn T (showOffer m e) := by
    rw [show A = _ from rfl,mem_lift,mem_earliest]
  by_cases ht : ∃ t, firstIn T t
  · obtain ⟨t,ht⟩ := ht
    obtain ⟨e,⟨he,hk⟩,rfl⟩ := ht.1.1
    have hu : firstIn A e :=
      ⟨(ha _).mpr ⟨he,hk,ht⟩,fun b hb => ht.2 (showOffer m b) ((ha _).mp hb).2.2.1⟩
    have hA : A.InjOn Prod.fst := hi.mono (fun _ h => h.1)
    have hT : T.InjOn Prod.fst := by
      rintro _ ⟨⟨a,⟨ha,_⟩,rfl⟩,_⟩ _ ⟨⟨b,⟨hb,_⟩,rfl⟩,_⟩ h
      exact congrArg (showOffer m) (hi ha hb h)
    exact (congrArg (showOffer m) (Slots.first_eq_of_inj hA hu)).trans (Slots.first_eq_of_inj hT ht).symm
  · have hn : ¬∃! t, firstIn T t := fun h => ht h.exists
    have hm : ¬∃! a, firstIn A a := by
      rintro ⟨a,h,_⟩
      exact ht ⟨_,((ha a).mp h.1).2.2⟩
    change showOffer m (first A) = first T
    rw [first,dite_eq_right hm,first,dite_eq_right hn]
    simp [showOffer,expiry,amount,source,rnd,(cutoff_pos m).not_gt]

theorem V_le (h : G.bounded B) (hb : G.bonus = 0) (m : ℕ) : (cut G m).V ≤ G.V := by
  have := sample_prob h
  have mp := (MeasurePreserving.id uniform).prod (out_map h m)
  have he := measurePreserving_snd (μ := uniform) (ν := G.sample)
  have ha := amounts_ae h (p:=fun x => 0 ≤ x) le_rfl (fun i hi => (h.2.2.1 i hi).1.2.1)
    (h.2.2.2.1.mono fun _ hx => hx.1)
  refine csSup_le ⟨_,wait,(cut G m).wait_legal,rfl⟩ ?_
  rintro _ ⟨r,hr,rfl⟩
  have hl := legal h hr
  apply le_trans _ (value_le_V h hl)
  unfold value
  rw [← integral_pull mp (g:=fun z => (cut G m).score ((cut G m).play r z))
    ((cut G m).measurable_score.comp hr.1)]
  refine integral_mono_ae (mp.integrable_comp_of_integrable (integrable_score (bounded h m) hr))
    (integrable_score h hl) ?_
  filter_upwards [he.quasiMeasurePreserving.ae (times_distinct h),
    he.quasiMeasurePreserving.ae (cloud_band h),he.quasiMeasurePreserving.ae ha] with z hi hw hz
  have hstream : stream (out m z.2) = stream (screened m z.2) := by
    rw [stream_out _ hw]
    exact Set.ext fun p => (mem_screen (D:=Ioi (cutoff m)) (ω:=z.2) (p:=p)).symm
  have hout : (cut G m).events (out m z.2) = seen m (G.events z.2) := by
    rw [seen_events,events,events,hstream]
    rfl
  let a := G.play (lift m (earliest r)) z
  have hplay : (cut G m).play r (z.1,out m z.2) = showOffer m a := by
    rw [play,hout]
    exact (first_lift m r z.1 _ hi).symm
  have ha' : 0 ≤ amount a := by
    rcases G.play_mem_or_expiry (lift m (earliest r)) z with ha|ha
    · exact hz _ ha
    · change 0 ≤ amount (G.play _ z)
      rw [ha]
      exact le_rfl
  change (cut G m).score ((cut G m).play r (z.1,out m z.2)) ≤ G.score a
  rw [hplay]
  simp only [score,show (cut G m).bonus = 0 from hb,hb,zero_mul,add_zero]
  exact add_le_add (rnd_le m ha') le_rfl

theorem universal (hs : Universal.Estimate) (h : G.bounded B) (hb : G.bonus = 0) :
    c * G.P ≤ G.V := by
  apply le_of_tendsto ((P_tends h).const_mul c)
  exact .of_forall fun m =>
    (Universal.finite_rate hs (bounded h m) (finite G m) (positive h m) hb).trans (V_le h hb m)


end Sharp.PS.Cut
