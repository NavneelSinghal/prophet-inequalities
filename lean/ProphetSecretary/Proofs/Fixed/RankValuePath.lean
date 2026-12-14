module

public import ProphetSecretary.Proofs.Fixed.RankValuePolicy

/-! Identify the switched payoff on each set of pending ordinary labels. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Classical Sharp.Cloud
namespace Sharp.Fixed.Rank
open Loss Reduction Game Gain Gain.Info
variable {F : Reduction} {A S : Finset ℕ} {t : ℝ} {w : Sample}


def chosen (F : Reduction) (t : ℝ) (w : Sample) :=
  eligible (switch F) 0 (F.E.G.events (clock F t w))

def errorAt (F : Reduction) (t : ℝ) (w : Sample) :=
  better F (clock F t w) - paid F.E.G (switch F) (clock F t w)

theorem sure_mem (h : F.base) (hg : Good F t w) :
    sure F t ∈ F.E.G.events (clock F t w) := by
  rw [early_events h hg]
  exact Or.inl rfl

theorem before (h : F.base) (hg : Good F t w) {e : Event} (he : e.1 < t) :
    e ∈ chosen F t w ↔ e ∈ ready F t w := by
  have hc : ((clock F t w).1 0).1 = t := time_clock _ _ _
  simp only [chosen,ready,eligible,mem_ofPred_eq,switch,seen h,hc]
  apply and_congr_right
  intro hm
  have hn : source e ≠ 1 := by
    rw [early_events h hg] at hm
    rcases hm with heq | ⟨i,hi,rfl⟩
    · exact (he.ne (congrArg Prod.fst heq)).elim
    exact hi.2
  rw [ite_eq_right (not_or.mpr ⟨hn,he.not_gt⟩)]

theorem active_after (hS : ↑S = F.labels) (hA : A ⊆ S)
    (hw : w ∈ slice S A t (earlier F t)) (i : ℕ) (hi : i ∈ F.E.G.active) :
    t < ((clock F t w).1 i).1 ↔ i ∈ A := by
  rw [← Finset.mem_coe,← pending_slice hS hA hw]
  refine ⟨fun ht => ⟨⟨hi,?_⟩,ht⟩,fun hi => hi.2⟩
  intro hz
  have : i = 0 := by omega
  rw [this] at ht
  exact ht.ne (time_clock F t w).symm

theorem at_sure (h : F.base) (hg : Good F t w) (hS : ↑S = F.labels) (hA : A ⊆ S)
    (ht : t ∈ Ico 0 1) (hw : w ∈ slice S A t (earlier F t)) :
    sure F t ∈ chosen F t w ↔ F.E.G.v A (1-t) < F.d := by
  have he : {i ∈ F.E.G.active | i+1 ≠ 1 ∧ t ≤ ((clock F t w).1 i).1} = A := by
    ext i
    constructor
    · rintro ⟨hi,hj,hl⟩
      apply (active_after hS hA hw i hi).mp
      refine lt_of_le_of_ne hl fun hh => ?_
      have hm : point (clock F t w) i ∈ F.E.G.events (clock F t w) := Or.inl ⟨i,hi,rfl⟩
      exact hj (congrArg source (hg.2 hm (sure_mem h hg) hh.symm))
    intro hi
    have hs : i ∈ F.labels := hS ▸ show i ∈ (S : Set ℕ) from hA hi
    exact ⟨hs.1,hs.2,((active_after hS hA hw i hs.1).mpr hi).le⟩
  have hn : source (sure F t) = 1 := rfl
  simp only [chosen,eligible,mem_ofPred_eq,sure_mem h hg,true_and,switch,hn,
    true_or,ite_true,Game.optimal,price_eq_trial,trialPrice]
  change F.E.G.v {i ∈ F.E.G.active | i+1 ≠ 1 ∧ t ≤ ((clock F t w).1 i).1}
    (max 0 (min 1 (1-t))) < F.d ↔ _
  rw [he,rem_eq (Ico_subset_Icc_self ht)]

theorem after_sure (h : F.base) (hg : Good F t w) (hS : ↑S = F.labels) (hA : A ⊆ S)
    (hw : w ∈ slice S A t (earlier F t)) {e : Event} (he : t < e.1) :
    e ∈ chosen F t w ↔ e ∈ eligible (F.E.G.subset A 1).optimal 0 (offers A (view A w)) := by
  have hs : ↑A ⊆ F.labels := by rw [← hS]; exact Finset.coe_subset.mpr hA
  have ho : offers A (view A w) = (F.E.G.subset A 1).events (clock F t w) := by
    rw [offers_view,events _ hg.1,active hs]
    apply Set.image_congr
    intro i hi
    have hn : i ≠ 0 := fun hh => (hs hi).2 (by rw [hh])
    simp [point,clock,refresh,hn]
  have hm : e ∈ F.E.G.events (clock F t w) ↔ e ∈ (F.E.G.subset A 1).events (clock F t w) := by
    rw [events _ hg.1,events _ hg.1,active hs]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i,(active_after hS hA hw i hi).mp he,rfl⟩
    exact fun hh => Set.image_mono (fun _ hi => (hs hi).1) hh
  let L := {i ∈ F.E.G.active | i+1 ≠ source e ∧ e.1 ≤ ((clock F t w).1 i).1}
  have hl : L ⊆ ↑A := fun i hi => (active_after hS hA hw i hi.1).mp (he.trans_le hi.2.2)
  have heq : {i ∈ (A : Set ℕ) | i+1 ≠ source e ∧ e.1 ≤ ((clock F t w).1 i).1} = L :=
    Set.ext fun i => ⟨fun hi => ⟨(hs hi.1).1,hi.2⟩,fun hi => ⟨hl hi,hi.2⟩⟩
  have hv : F.E.G.v L (remaining e) = (F.E.G.subset A 1).v L (remaining e) := by
    have ha : F.E.G.active ∩ (A : Set ℕ) ∩ L = F.E.G.active ∩ L :=
      by rw [inter_assoc,inter_eq_self_of_subset_right hl]
    simp only [v,Game.subset,one_mul,ENNReal.ofReal_one,one_smul,ha]
  have hc : ((clock F t w).1 0).1 = t := time_clock _ _ _
  simp only [chosen,eligible,mem_ofPred_eq,ho,hm,switch,seen h,hc,he,or_true,
    ite_true,Game.optimal,price_eq_trial,trialPrice,active hs,heq]
  rw [show max 0 (min 1 (1-e.1)) = remaining e from rfl,← hv]



theorem error_slice (h : F.base) (hg : Good F t w) (hS : ↑S = F.labels) (hA : A ⊆ S)
    (ht : t ∈ Ico 0 1) (hw : w ∈ slice S A t (earlier F t)) :
    errorAt F t w = err F A t (view A w) := by
  have hr := ready_slice h hg hS hA ht hw
  have hl (e : Event) (he : e ∈ ready F t w) : t ≤ e.1 := by
    rcases (hr _).mp he with ⟨rfl,_⟩ | he'
    · exact le_rfl
    obtain ⟨j,rfl⟩ := he'.1
    exact (hw.1 _ j.property).le
  have hc (e : Event) (he : e ∈ chosen F t w) : t ≤ e.1 :=
    le_of_not_gt fun hh => hh.not_ge (hl _ ((before h hg hh).mp he))
  have hn := late_first (ready_fin h hg) (ready_inj hg) ht hl
  have hs : ↑A ⊆ F.labels := by rw [← hS]; exact Finset.coe_subset.mpr hA
  unfold errorAt better branch
  rw [time_clock]
  change (if (first (ready F t w)).1 < t then _ else _) - _ = _
  rw [ite_eq_right hn.not_gt]
  simp only [time_clock]
  rw [pending_slice hS hA hw,rem_eq (Ico_subset_Icc_self ht),v_eq hs]
  unfold err
  congr 1
  change F.E.G.score (first (chosen F t w)) = _
  split
  next hh =>
    have hm : firstIn (chosen F t w) (sure F t) := ⟨(at_sure h hg hS hA ht hw).mpr hh,hc⟩
    rw [PS.Slots.first_eq_of_inj (show (chosen F t w).InjOn Prod.fst from hg.2.mono fun _ he => he.1) hm]
    simp [Game.score,sure,elapsed,amount,rate_one h,bonus_zero h,min_eq_right ht.2.le,add_comm]
  next hh =>
    have heq : chosen F t w = eligible (F.E.G.subset A 1).optimal 0 (offers A (view A w)) := by
      ext e
      constructor
      · intro he
        have hlt : t < e.1 := by
          refine lt_of_le_of_ne (hc _ he) fun heq => ?_
          have hse : sure F t = e := hg.2 (sure_mem h hg) he.1 heq
          exact hh ((at_sure h hg hS hA ht hw).mp (hse.symm ▸ he))
        exact (after_sure h hg hS hA hw hlt).mp he
      intro he
      have hlt : t < e.1 := by
        obtain ⟨j,rfl⟩ := he.1
        exact hw.1 _ j.property
      exact (after_sure h hg hS hA hw hlt).mpr he
    rw [heq]
    rfl

theorem error_uncovered (h : F.base) (hg : Good F t w) (hS : ↑S = F.labels)
    (hn : ∀ A ⊆ S, w ∉ slice S A t (earlier F t)) : errorAt F t w = 0 := by
  let A := S.filter fun i => t < (w.1 i).1
  have hex : ∃ e ∈ ready F t w, e.1 < t := by
    by_contra! hno
    apply hn A (Finset.filter_subset _ _)
    refine ⟨fun i hi => (Finset.mem_filter.mp hi).2,fun i hi => ?_⟩
    obtain ⟨hs,ha⟩ := Finset.mem_sdiff.mp hi
    have hi : i ∈ F.labels := hS ▸ show i ∈ (S : Set ℕ) from hs
    have ht : (w.1 i).1 ≤ t := le_of_not_gt fun hlt => ha (Finset.mem_filter.mpr ⟨hs,hlt⟩)
    refine ⟨ht,le_of_not_gt fun hp => ?_⟩
    have he : point w i ∈ ready F t w := by
      rw [ready_point h hg hi,ite_eq_right ht.not_gt]
      exact hp
    have hz : sure F t ∈ F.E.G.events (clock F t w) := by
      rw [early_events h hg]
      exact Or.inl rfl
    exact hi.2 (congrArg source (hg.2 he.1 hz (le_antisymm ht (hno _ he))))
  obtain ⟨e,he,ht⟩ := hex
  obtain ⟨b,hb,hmin⟩ := exists_min_image _ Prod.fst (ready_fin h hg) ⟨e,he⟩
  have hlt : (first (ready F t w)).1 < t := by
    rw [PS.Slots.first_eq_of_inj (ready_inj hg) ⟨hb,hmin⟩]
    exact lt_of_le_of_lt (hmin e he) ht
  have hm : firstIn (chosen F t w) b := by
    have hh := lt_of_le_of_lt (hmin e he) ht
    refine ⟨(before h hg hh).mpr hb,fun a ha => ?_⟩
    by_cases hlt : a.1 < t
    · exact hmin _ ((before h hg hlt).mp ha)
    exact hh.le.trans (not_lt.mp hlt)
  unfold errorAt better branch
  rw [time_clock]
  change (if (first (ready F t w)).1 < t then _ else _) - _ = _
  rw [ite_eq_left hlt]
  change F.E.G.score (first (ready F t w)) - F.E.G.score (first (chosen F t w)) = 0
  rw [PS.Slots.first_eq_of_inj (ready_inj hg) ⟨hb,hmin⟩,
    PS.Slots.first_eq_of_inj (show (chosen F t w).InjOn Prod.fst from hg.2.mono fun _ he => he.1) hm,sub_self]

theorem error_partition (h : F.base) (hg : Good F t w) (hS : ↑S = F.labels) :
    errorAt F t w =
      ∑ A ∈ S.powerset, (slice S A t (earlier F t)).indicator (errorAt F t) w := by
  by_cases hn : ∀ A ⊆ S, w ∉ slice S A t (earlier F t)
  · rw [error_uncovered h hg hS hn]
    exact (Finset.sum_eq_zero fun A hA => indicator_of_notMem
      (hn A (Finset.mem_powerset.mp hA)) _).symm
  push Not at hn
  obtain ⟨A,hA,hw⟩ := hn
  rw [Finset.sum_eq_single_of_mem A (Finset.mem_powerset.mpr hA),indicator_of_mem hw]
  intro B hB hne
  refine indicator_of_notMem (fun hb => hne ?_) _
  exact Finset.coe_injective ((pending_slice hS (Finset.mem_powerset.mp hB) hb).symm.trans
    (pending_slice hS hA hw))

end Sharp.Fixed.Rank
