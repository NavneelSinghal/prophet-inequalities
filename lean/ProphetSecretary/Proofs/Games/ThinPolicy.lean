module

public import ProphetSecretary.Proofs.Games.ThinRank

/-! Thinning in ps/at.tex, Lemma lem:slope. The decision for a point only
uses its rank among earlier observations in the same band. A sample with
one slot per batch realizes the filtered history for every input array. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical Sharp.Cloud

namespace Sharp.PS.Thin
open Game

def retain (p : ℝ) (q : ℕ → ℕ → ℝ) (E : Set Event) (e : Event) : Prop :=
  source e ≠ 0 ∨ ∀ k, amount e ∈ band k → q k (rank E k e.1) ≤ p

def filtered (p : ℝ) (q : ℕ → ℕ → ℝ) (E : Set Event) : Set Event :=
  {e ∈ E | retain p q E e}

def thin (p : ℝ) (q : ℕ → ℕ → ℝ) (r : Policy) : Policy :=
  fun u E e => retain p q E e ∧ earliest r u (filtered p q E) e

theorem retain_before (p : ℝ) (q : ℕ → ℕ → ℝ) (E : Set Event) {e : Event} {t : ℝ}
    (ht : e.1 ≤ t) : retain p q {a ∈ E | a.1 < t} e = retain p q E e := by
  have he (k : ℕ) : rank {a ∈ E | a.1 < t} k e.1 = rank E k e.1 := by
    unfold rank
    congr 1
    ext a
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.2.2.trans_le ht⟩,h.2⟩⟩
  simp only [retain,he]

theorem filtered_before (p : ℝ) (q : ℕ → ℕ → ℝ) (E : Set Event) (t : ℝ) :
    filtered p q {a ∈ E | a.1 < t} = {a ∈ filtered p q E | a.1 < t} := by
  ext a
  constructor
  · rintro ⟨⟨ha,ht⟩,hr⟩
    rw [retain_before p q E ht.le] at hr
    exact ⟨⟨ha,hr⟩,ht⟩
  · rintro ⟨⟨ha,hr⟩,ht⟩
    exact ⟨⟨ha,ht⟩,by rw [retain_before p q E ht.le]; exact hr⟩

theorem eligible_thin (p : ℝ) (q : ℕ → ℕ → ℝ) (r : Policy) (u : ℝ) (E : Set Event) :
    eligible (thin p q r) u E = eligible (earliest r) u (filtered p q E) := by
  ext e
  simp only [eligible,thin,mem_ofPred_eq,filtered_before,retain_before p q E (e:=e) le_rfl]
  exact and_assoc.symm

theorem play_thin (G : Game) (p : ℝ) (q : ℕ → ℕ → ℝ) (r : Policy) (z : ℝ × Sample) :
    G.play (thin p q r) z = first (eligible r z.1 (filtered p q (G.events z.2))) := by
  have he (E : Set Event) : firstIn (eligible (earliest r) z.1 E) = firstIn (eligible r z.1 E) :=
    funext fun _ => propext (firstIn_earliest _ _ _ _)
  rw [play,eligible_thin]
  simp only [first,he]

theorem measurable_retain (G : Game) (p : ℝ)
    {e : Sample → Event} (he : Measurable e) :
    MeasurableSet {z : Sample × (ℕ → ℕ → ℝ) | retain p z.2 (G.events z.1) (e z.1)} := by
  rw [measurableSet_setOfPred]
  refine Measurable.or ?_ (Measurable.forall fun k => ?_)
  · exact (measurableSet_setOfPred.mp (measurableSet_eq_fun
      (he.snd.fst.comp measurable_fst) measurable_const)).not
  have hr := (measurable_rank G k).comp (measurable_id.prodMk he.fst)
  have heval : Measurable (fun z : (ℕ → ℝ) × ℕ => z.1 z.2) :=
    measurable_from_prod_countable_left fun n => measurable_pi_apply n
  have hk : Measurable (fun z : Sample × (ℕ → ℕ → ℝ) => z.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  have hq : Measurable (fun z : Sample × (ℕ → ℕ → ℝ) =>
      z.2 k (rank (G.events z.1) k (e z.1).1)) :=
    heval.comp (hk.prodMk (hr.comp measurable_fst))
  exact (measurableSet_setOfPred.mp ((he.snd.snd.comp measurable_fst) (band_measurable k))).imp
    (measurableSet_setOfPred.mp (measurableSet_le hq measurable_const))

def slot (k i : ℕ) (w : Sample) : Event :=
  (((w.2 k).2 i).1,0,((w.2 k).2 i).2)

def flattenBatch (G : Game) (p : ℝ) (z : Sample × (ℕ → ℕ → ℝ)) (k i : ℕ) : Batch :=
  (if i < (z.1.2 k).1 ∧ retain p z.2 (G.events z.1) (slot k i z.1) then 1 else 0,
    fun _ => (z.1.2 k).2 i)

def flatten (G : Game) (p : ℝ) (z : Sample × (ℕ → ℕ → ℝ)) : Sample :=
  (z.1.1,fun n => flattenBatch G p z n.unpair.1 n.unpair.2)

theorem measurable_flatten (G : Game) (p : ℝ) : Measurable (flatten G p) := by
  have hm (k i : ℕ) : Measurable (fun z => flattenBatch G p z k i) := by
    have hs : Measurable (slot k i) := measurable_readEvent (.inr (k,i))
    exact (Measurable.ite ((measurableSet_lt measurable_const
      ((measurable_pi_apply k).comp measurable_fst.snd).fst).inter
      (measurable_retain G p hs)) measurable_const measurable_const).prodMk
        (Measurable.of_eval fun _ =>
          (measurable_pi_apply i).comp ((measurable_pi_apply k).comp measurable_fst.snd).snd)
  exact measurable_fst.fst.prodMk (Measurable.of_eval fun n => hm n.unpair.1 n.unpair.2)

theorem mem_flatten {G : Game} {p : ℝ} {q : ℕ → ℕ → ℝ} {w : Sample} {x : ℝ × ℝ} :
    x ∈ stream (flatten G p (w,q)) ↔ x ∈ stream w ∧ retain p q (G.events w) (x.1,0,x.2) := by
  constructor
  · intro hx
    obtain ⟨n,j,hj,rfl⟩ := mem_iUnion.mp hx
    change j < (if n.unpair.2 < (w.2 n.unpair.1).1 ∧
        retain p q (G.events w) (slot n.unpair.1 n.unpair.2 w) then 1 else 0) at hj
    split at hj
    next ht => exact ⟨mem_iUnion.mpr ⟨_,_,ht.1,rfl⟩,ht.2⟩
    next => exact (Nat.not_lt_zero _ hj).elim
  · rintro ⟨hx,hr⟩
    obtain ⟨k,i,hi,rfl⟩ := mem_iUnion.mp hx
    change i < (w.2 k).1 at hi
    change retain p q (G.events w) (slot k i w) at hr
    refine mem_iUnion.mpr ⟨Nat.pair k i,0,?_,?_⟩ <;> simp [flatten,flattenBatch,hi,hr]

variable {G H : Game} {r : Policy}

theorem events_flatten (p : ℝ) (q : ℕ → ℕ → ℝ) (ha : G.active = H.active) (w : Sample) :
    H.events (flatten G p (w,q)) = filtered p q (G.events w) := by
  ext a
  constructor
  · rintro (⟨i,hi,rfl⟩|⟨x,hx,rfl⟩)
    · exact ⟨Or.inl ⟨i,ha.symm ▸ hi,rfl⟩,Or.inl (Nat.succ_ne_zero _)⟩
    · exact ⟨Or.inr ⟨_,(mem_flatten.mp hx).1,rfl⟩,(mem_flatten.mp hx).2⟩
  · rintro ⟨⟨i,hi,rfl⟩|⟨x,hx,rfl⟩,hr⟩
    · exact Or.inl ⟨_,ha ▸ hi,rfl⟩
    · exact Or.inr ⟨_,mem_flatten.mpr ⟨hx,hr⟩,rfl⟩

theorem legal_thin (p : ℝ) (q : ℕ → ℕ → ℝ) (ha : G.active = H.active) (hr : H.Legal r) :
    G.Legal (thin p q r) := by
  have he (z : ℝ × Sample) : G.candidates (thin p q r) z =
      H.candidates (earliest r) (z.1,flatten G p (z.2,q)) := by
    unfold candidates
    rw [eligible_thin,events_flatten p q ha]
  refine legal_of_decisions ?_ (.of_forall fun z hn => ?_)
  · intro e hm
    simp_rw [he]
    exact measurable_candidates_comp (legal_earliest (G:=H) (H:=H) rfl hr)
      (measurable_fst.prodMk ((measurable_flatten G p).comp
        (measurable_snd.prodMk measurable_const))) (hm.comp measurable_snd)
  · rw [he] at hn ⊢
    obtain ⟨e,he⟩ := hn
    exact ⟨e,(firstIn_earliest _ _ _ _).mpr ((mem_earliest _ _ _ _).mp he)⟩

theorem measurable_play_thin (p : ℝ) (ha : G.active = H.active) (hr : H.Legal r) :
    Measurable (fun z : (ℝ × Sample) × (ℕ → ℕ → ℝ) => G.play (thin p z.2 r) z.1) := by
  have he (z : (ℝ × Sample) × (ℕ → ℕ → ℝ)) :
      G.play (thin p z.2 r) z.1 = H.play r (z.1.1,flatten G p (z.1.2,z.2)) := by
    rw [play_thin,play,events_flatten _ _ ha]
  simp_rw [he]
  exact hr.1.comp (measurable_fst.fst.prodMk
    ((measurable_flatten G p).comp (measurable_fst.snd.prodMk measurable_snd)))

end Sharp.PS.Thin
