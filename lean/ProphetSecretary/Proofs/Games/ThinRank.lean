module

public import ProphetSecretary.Proofs.Games.Truncate
public import ProphetSecretary.Proofs.Games.SlotsDistinct

/-! The player can index the thinning decisions by the number of earlier
observed stream points in the same band. Private sample indices are used
only in the proofs of measurability and distinctness. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical Sharp.Cloud

namespace Sharp.PS.Thin
open Game

def rank (E : Set Event) (k : ℕ) (t : ℝ) : ℕ :=
  {a ∈ E | source a = 0 ∧ amount a ∈ band k ∧ a.1 < t}.ncard

def past (G : Game) (k : ℕ) (z : Sample × ℝ) :=
  {a ∈ G.events z.1 | source a = 0 ∧ amount a ∈ band k ∧ a.1 < z.2}

theorem past_witness (G : Game) (k n : ℕ) (z : Sample × ℝ) :
    (n : ℕ∞) ≤ (past G k z).encard ↔ ∃ f : Fin n → Ticket,
      (∀ i, G.visible z.1 (f i) ∧ source (readEvent z.1 (f i)) = 0 ∧
        amount (readEvent z.1 (f i)) ∈ band k ∧ (readEvent z.1 (f i)).1 < z.2) ∧
      Function.Injective (fun i => readEvent z.1 (f i)) := by
  rw [le_encard_iff_exists_fin_injective]
  constructor
  · rintro ⟨g,hg,hi⟩
    choose f hf he using fun i => mem_events.mp (hg i).1
    exact ⟨f,fun i => ⟨hf i,by rw [he]; exact (hg i).2⟩,
      by simpa only [he] using hi⟩
  · rintro ⟨f,hf,hi⟩
    exact ⟨_,fun i => ⟨mem_events.mpr ⟨_,(hf i).1,rfl⟩,(hf i).2⟩,hi⟩

theorem measurable_past_ge (G : Game) (k n : ℕ) :
    MeasurableSet {z | (n : ℕ∞) ≤ (past G k z).encard} := by
  have he (i : Ticket) : Measurable (fun z : Sample × ℝ => readEvent z.1 i) :=
    (measurable_readEvent i).comp measurable_fst
  simp_rw [past_witness]
  rw [measurableSet_setOfPred]
  refine Measurable.exists fun f => Measurable.and (Measurable.forall fun i => ?_) ?_
  · have hm := he (f i)
    exact (measurableSet_setOfPred.mp (measurable_fst (G.measurable_visible (f i)))).and
      ((measurableSet_setOfPred.mp (hm.snd.fst (measurableSet_singleton 0))).and
        ((measurableSet_setOfPred.mp (hm.snd.snd (band_measurable k))).and
          (measurableSet_setOfPred.mp (measurableSet_lt hm.fst measurable_snd))))
  · change Measurable (fun z : Sample × ℝ => ∀ i j,
      readEvent z.1 (f i) = readEvent z.1 (f j) → i = j)
    exact Measurable.forall fun i => Measurable.forall fun j =>
      (measurableSet_setOfPred.mp (measurableSet_eq_fun (he (f i)) (he (f j)))).imp
        measurable_const

/-- Count distinct events, including on exceptional arrays with duplicate
tickets. The extended cardinal also accounts for infinite histories. -/
theorem measurable_rank (G : Game) (k : ℕ) :
    Measurable (fun z : Sample × ℝ => rank (G.events z.1) k z.2) := by
  have hm : Measurable (fun z => (past G k z).encard) := by
    refine ENat.measurable_iff.mpr fun n => ?_
    have he : (fun z => (past G k z).encard) ⁻¹' {(n : ℕ∞)} =
        {z | (n : ℕ∞) ≤ (past G k z).encard} ∩
          {z | ((n+1 : ℕ) : ℕ∞) ≤ (past G k z).encard}ᶜ := by
      ext z
      simp only [mem_preimage,mem_singleton_iff,mem_inter_iff,mem_ofPred_eq,mem_compl_iff,
        Nat.cast_succ,ENat.natCast_add_one_le_iff,not_lt]
      exact ⟨fun h => ⟨h.ge,h.le⟩,fun h => le_antisymm h.2 h.1⟩
    rw [he]
    exact (measurable_past_ge G k n).inter (measurable_past_ge G k (n+1)).compl
  exact (measurable_of_countable ENat.toNat).comp hm

variable {G : Game} {B : ℝ} {w : Sample}

theorem past_finite (G : Game)
    (hw : ∀ k, ∀ p ∈ cloud (w.2 k), p.2 ∈ band k) (k : ℕ) (t : ℝ) :
    (past G k (w,t)).Finite := by
  have hc : (cloud (w.2 k)).Finite := (finite_Iio (w.2 k).1).image _
  apply (hc.image (fun p => (p.1,0,p.2))).subset
  rintro a ⟨⟨i,hi,rfl⟩|⟨p,hp,rfl⟩,hs,ha,_⟩
  · exact (Nat.succ_ne_zero i hs).elim
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hp
    have hjk : j = k := by
      by_contra hn
      exact disjoint_left.mp (band_disjoint hn) (hw j p hj) ha
    subst j
    exact ⟨p,hj,rfl⟩

theorem rank_lt (G : Game) (hw : ∀ k, ∀ p ∈ cloud (w.2 k), p.2 ∈ band k)
    {k i : ℕ} (hi : i < (w.2 k).1) {t : ℝ} (ht : ((w.2 k).2 i).1 < t) :
    rank (G.events w) k ((w.2 k).2 i).1 < rank (G.events w) k t := by
  let p := (w.2 k).2 i
  have hp : p ∈ cloud (w.2 k) := ⟨i,hi,rfl⟩
  refine ncard_lt_ncard ⟨?_,?_⟩ (past_finite G hw k t)
  · rintro a ⟨ha,hs,hk,hat⟩
    exact ⟨ha,hs,hk,hat.trans ht⟩
  · intro h
    have ha : (p.1,0,p.2) ∈ past G k (w,t) :=
      ⟨Or.inr ⟨p,mem_iUnion.mpr ⟨k,hp⟩,rfl⟩,rfl,hw k p hp,ht⟩
    exact lt_irrefl p.1 (h ha).2.2.2

theorem rank_inj (h : G.bounded B) :
    ∀ᵐ w ∂G.sample, ∀ k, Set.InjOn
      (fun i => rank (G.events w) k ((w.2 k).2 i).1) (Iio (w.2 k).1) := by
  filter_upwards [Cut.cloud_band h,ticket_times_distinct h] with w hw hd k i hi j hj he
  rcases lt_trichotomy ((w.2 k).2 i).1 ((w.2 k).2 j).1 with ht|ht|ht
  · exact ((rank_lt G hw hi ht).ne he).elim
  · have hij : (Sum.inr (k,i) : Ticket) = Sum.inr (k,j) := hd ht
    simpa using hij
  · exact ((rank_lt G hw hj ht).ne he.symm).elim

end Sharp.PS.Thin
