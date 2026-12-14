module

public import ProphetSecretary.Proofs.Games.Prize
public import ProphetSecretary.Proofs.Games.SlotsTransfer
public import ProphetSecretary.Proofs.Games.LocalFiniteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter ProbabilityTheory
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Game.Prize
open PS.Slots
variable {G : Game} {B H J : ℝ} {ν : Law}

/-! Add the option to stop at the first large prize. The old policy
runs on the history with those marks omitted. Only the new prize
candidates need a finiteness argument. -/

def intercept (H : ℝ) (r : Policy) : Policy :=
  fun u E e => screen (Iio H) (earliest r) u E e ∨ amount e = H

theorem eligible_intercept (r : Policy) (u : ℝ) (E : Set Event) :
    eligible (intercept H r) u E =
      eligible (screen (Iio H) (earliest r)) u E ∪ {e ∈ E | amount e = H} := by
  ext e
  simp only [eligible,intercept,mem_ofPred_eq,mem_union,and_or_left]

private theorem first_union {E D : Set Event}
    (hE : E.Nonempty → ∃ e, firstIn E e) (hf : D.Finite)
    (hne : (E ∪ D).Nonempty) : ∃ e, firstIn (E ∪ D) e := by
  rcases E.eq_empty_or_nonempty with h|h
  · rw [h,empty_union] at hne ⊢
    obtain ⟨e,he,ht⟩ := exists_min_image _ Prod.fst hf hne
    exact ⟨e,he,ht⟩
  rcases D.eq_empty_or_nonempty with d|d
  · rw [d,union_empty]
    exact hE h
  obtain ⟨e,he,ht⟩ := hE h
  obtain ⟨b,hb,hs⟩ := exists_min_image _ Prod.fst hf d
  rcases le_total e.1 b.1 with h|h
  · exact ⟨e,Or.inl he,fun a ha => ha.elim (ht _) (fun ha => h.trans (hs _ ha))⟩
  exact ⟨b,Or.inr hb,fun a ha => ha.elim (fun ha => h.trans (ht _ ha)) (hs _)⟩

theorem intercept_legal (h : G.bounded H) (hp : 0 < H) {r : Policy} {F : Game}
    (ha : G.active = F.active) (hr : F.Legal r) : G.Legal (intercept H r) := by
  have := sample_prob h
  have hs := legal_screen ha (measurableSet_Iio (a := H)) hr
  apply legal_of_decisions
  · intro e he
    simp only [candidates,eligible_intercept,mem_union,mem_ofPred_eq]
    exact (hs.2.1 e he).union ((measurable_snd (G.measurable_event he)).inter
      (measurableSet_eq_fun (he.snd.snd.comp measurable_snd) measurable_const))
  · have hf := (measurePreserving_snd (μ := uniform)).quasiMeasurePreserving.ae
      (locally_finite h)
    filter_upwards [hs.2.2,hf] with z hz hfin
    simp only [candidates,eligible_intercept]
    refine first_union hz ((hfin (H/2) (half_pos hp)).subset ?_)
    exact fun e he => ⟨he.1,he.2.symm ▸ half_lt_self hp⟩

theorem intercept_union {E : Set Event} {b : Batch} (r : Policy) (u : ℝ)
    (hE : ∀ e ∈ E, amount e < H) (hb : ∀ z ∈ cloud b, z.2 = H) :
    eligible (intercept H r) u (E ∪ pointsOf b) = eligible (earliest r) u E ∪ pointsOf b := by
  have hD : ∀ e ∈ pointsOf b, amount e = H ∧ source e = 0 := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨hb p hp,rfl⟩
  have he : {e ∈ E ∪ pointsOf b | keepMark (Iio H) e} = E := by
    ext e
    refine ⟨fun h => h.1.resolve_right (fun k => ?_),
      fun h => ⟨Or.inl h,Or.inr (hE e h)⟩⟩
    exact (h.2.resolve_left (not_not.mpr (hD e k).2) : amount e < H).ne (hD e k).1
  have hd : {e ∈ E ∪ pointsOf b | amount e = H} = pointsOf b := by
    ext e
    exact ⟨fun h => h.1.resolve_left (fun k => (hE _ k).ne h.2),
      fun h => ⟨Or.inr h,(hD _ h).1⟩⟩
  rw [eligible_intercept,eligible_screen,he,hd]

/-- On a coupled path with distinct times, the payment equals H if
a prize arrives by the original stopping time, and otherwise agrees
with the original payment. -/
theorem intercept_payment {E : Set Event} {b : Batch} (r : Policy) (u : ℝ)
    (ht : ∀ e ∈ E, e.1 ∈ Ioc (0:ℝ) 1) (ht' : ∀ e ∈ pointsOf b, e.1 ≤ 1)
    (hE : ∀ e ∈ E, amount e < H) (hb : ∀ z ∈ cloud b, z.2 = H)
    (hi : (E ∪ pointsOf b).InjOn Prod.fst) :
    let a := first (eligible r u E)
    amount (first (eligible (intercept H r) u (E ∪ pointsOf b))) =
      amount a + (H-amount a)*hit (elapsed a) b := by
  intro a
  rw [intercept_union r u hE hb]
  let T := eligible (earliest r) u E
  have _hT : T.InjOn Prod.fst := hi.mono (fun _ he => Or.inl he.1)
  have he : ∀ e ∈ T, e = a := by
    intro e he
    have hu : (eligible r u E).InjOn Prod.fst := hi.mono (fun _ h => Or.inl h.1)
    exact (first_eq_of_inj hu ((mem_earliest _ _ _ _).mp he)).symm
  have he' : first T = a := by
    have h : firstIn T = firstIn (eligible r u E) :=
      funext fun _ => propext (firstIn_earliest _ _ _ _)
    change first T = first (eligible r u E)
    unfold first
    simp only [h]
  have hi' : (T ∪ pointsOf b).InjOn Prod.fst :=
    hi.mono (union_subset_union (fun _ h => h.1) (Subset.refl _))
  have hf : (pointsOf b).Finite := ((finite_Iio b.1).image b.2).image _
  change amount (first (T ∪ pointsOf b)) = _
  unfold hit ind
  split_ifs with hh
  · obtain ⟨i,hix,hi₀⟩ := hh
    have hm : ((b.2 i).1,0,(b.2 i).2) ∈ pointsOf b := ⟨b.2 i,⟨i,hix,rfl⟩,rfl⟩
    obtain ⟨d,hd,hmin⟩ := exists_min_image _ Prod.fst hf ⟨_,hm⟩
    have hda : d.1 ≤ a.1 := (hmin _ hm).trans (hi₀.trans (min_le_right _ _))
    have hfirst : firstIn (T ∪ pointsOf b) d :=
      ⟨Or.inr hd,fun e hm => hm.elim (fun h => by rw [he e h];exact hda) (hmin _)⟩
    rw [first_eq_of_inj hi' hfirst,mul_one,add_sub_cancel]
    obtain ⟨p,hp,rfl⟩ := hd
    exact hb p hp
  · have hlate : ∀ e ∈ pointsOf b, elapsed a < e.1 := by
      rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
      exact lt_of_not_ge (fun h => hh ⟨i,hi,h⟩)
    rw [mul_zero,add_zero]
    rcases T.eq_empty_or_nonempty with h|⟨e,h⟩
    · have ha : a = expiry := by
        rw [← he',h]
        simp [first,firstIn]
      have hD : pointsOf b = ∅ := by
        refine eq_empty_of_forall_notMem fun d hd => ?_
        have hl := hlate d hd
        rw [ha,show elapsed expiry = 1 by norm_num [elapsed,expiry]] at hl
        exact hl.not_ge (ht' d hd)
      rw [hD,union_empty,he']
    have ha := he e h
    subst e
    have hl := min_eq_right (ht a h.1).2
    have hf' : firstIn (T ∪ pointsOf b) a :=
      ⟨Or.inl h, fun d hd => hd.elim (fun hh => (congrArg Prod.fst (he d hh).symm).le)
        (fun hh => hl.ge.trans (hlate d hh).le)⟩
    rw [first_eq_of_inj hi' hf']

end Sharp.Game.Prize
