module

public import ProphetSecretary.Proofs.Fixed.InformationPost
public import ProphetSecretary.Proofs.Fixed.InformationIntegral
public import ProphetSecretary.Proofs.Games.NextLabels
public import ProphetSecretary.Proofs.Games.LocalFiniteness
public import ProphetSecretary.Proofs.Games.SlotsTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Classical Sharp.Cloud
namespace Sharp.Fixed.Gain
open Loss Reduction Game

variable {F : Reduction} {A S : Finset ℕ} {s t B : ℝ} {i : ℕ}

namespace Info

variable {w : Sample}

def Good (F : Reduction) (t : ℝ) (w : Sample) :=
  stream (clock F t w) = ∅ ∧ (F.E.G.events (clock F t w)).InjOn Prod.fst

theorem good_ae (h : F.base) : ∀ᵐ t ∂uniform, ∀ᵐ w ∂F.E.G.sample, Good F t w := by
  obtain ⟨B,hB⟩ := h.1.1.1
  have := sample_prob hB
  exact Measure.ae_ae_of_ae_prod ((clock_map h).quasiMeasurePreserving.ae
    ((PS.Clocks.empty_stream hB h.2.1).and (times_distinct hB)))

theorem time_clock (F : Reduction) (t : ℝ) (w : Sample) : time (clock F t w) = t := by
  simp [time,clock,refresh]

def sure (F : Reduction) (t : ℝ) : Event := (t,1,F.d)

theorem early_events (h : F.base) (hg : Good F t w) :
    F.E.G.events (clock F t w) = insert (sure F t) (point w '' F.labels) := by
  rw [events _ hg.1]
  have h0 : point (clock F t w) 0 = sure F t := by simp [point,sure,clock,refresh]
  have hi (i : ℕ) (hne : i ≠ 0) : point (clock F t w) i = point w i := by
    simp [point,clock,refresh,hne]
  ext e
  constructor
  · rintro ⟨i,hi',rfl⟩
    by_cases hz : i = 0
    · exact Or.inl (hz.symm ▸ h0)
    · exact Or.inr ⟨i,⟨hi',by omega⟩,(hi i hz).symm⟩
  rintro (rfl | ⟨i,hi',rfl⟩)
  · exact ⟨0,zero_mem h,h0⟩
  exact ⟨i,hi'.1,hi i (fun hh => hi'.2 (by rw [hh]))⟩

def ready (F : Reduction) (t : ℝ) (w : Sample) :=
  eligible F.test 0 (F.E.G.events (clock F t w))

theorem ready_inj (hg : Good F t w) : (ready F t w).InjOn Prod.fst :=
  hg.2.mono fun _ he => he.1

theorem ready_fin (h : F.base) (hg : Good F t w) : (ready F t w).Finite := by
  have hh : (F.E.G.events (clock F t w)).Finite := by
    rw [events _ hg.1]
    exact h.2.2.1.image _
  exact hh.subset fun _ he => he.1

theorem ready_sure (h : F.base) (hg : Good F t w) (ht : t ∈ Ico 0 1) :
    sure F t ∈ ready F t w ↔ 1-t ≤ F.a := by
  have hm : sure F t ∈ F.E.G.events (clock F t w) := by rw [early_events h hg]; exact Or.inl rfl
  simp only [ready,eligible,mem_ofPred_eq,hm,true_and,test]
  simp [sure,source,remaining,rem_eq (Ico_subset_Icc_self ht)]

theorem ready_point (h : F.base) (hg : Good F t w) (hi : i ∈ F.labels) :
    point w i ∈ ready F t w ↔ F.d + F.G *
      (if t < (w.1 i).1 then F.plan.v (remaining (point w i)) else
        F.plan.U (remaining (point w i))) < (w.1 i).2 := by
  have hm : point w i ∈ F.E.G.events (clock F t w) := by
    rw [early_events h hg]
    exact Or.inr ⟨i,hi,rfl⟩
  have hn : source (point w i) ≠ 1 := hi.2
  have hh : ((clock F t w).1 0).1 = t := time_clock _ _ _
  simp only [ready,eligible,mem_ofPred_eq,hm,true_and,test,ite_eq_right hn,seen h,hh]
  rfl

theorem pending_slice (hS : ↑S = F.labels) (hA : A ⊆ S)
    (hw : w ∈ slice S A t (earlier F t)) :
    F.E.ordinary.pending (clock F t w) t = A := by
  have hp (i : ℕ) (hi : i ∈ F.labels) : (clock F t w).1 i = w.1 i :=
    Function.update_of_ne (show i ≠ 0 from fun hh => hi.2 (by rw [hh])) _ _
  ext i
  constructor
  · rintro ⟨hi,ht⟩
    rw [hp i hi] at ht
    by_contra hn
    have hs : i ∈ (S : Set ℕ) := hS.symm ▸ hi
    exact ht.not_ge (hw.2 i (Finset.mem_sdiff.mpr ⟨hs,hn⟩)).1
  · intro hi
    have hs : i ∈ F.labels := hS ▸ show i ∈ (S : Set ℕ) from hA hi
    exact ⟨hs,by rw [hp i hs]; exact hw.1 _ hi⟩

theorem ready_slice (h : F.base) (hg : Good F t w) (hS : ↑S = F.labels) (hA : A ⊆ S)
    (ht : t ∈ Ico 0 1) (hw : w ∈ slice S A t (earlier F t)) (e : Event) :
    e ∈ ready F t w ↔ e = sure F t ∧ 1-t ≤ F.a ∨ e ∈ possible F (offers A (view A w)) := by
  rw [offers_view]
  constructor
  · intro he
    have hm := he.1
    rw [early_events h hg] at hm
    rcases hm with heq | ⟨i,hi,rfl⟩
    · exact Or.inl ⟨heq,(ready_sure h hg ht).mp (heq ▸ he)⟩
    right
    have hp := (ready_point h hg hi).mp he
    by_cases ha : i ∈ A
    · rw [ite_eq_left (hw.1 i ha)] at hp
      exact ⟨⟨i,ha,rfl⟩,hp⟩
    · have hs : i ∈ (S : Set ℕ) := hS.symm ▸ hi
      have hh := hw.2 i (Finset.mem_sdiff.mpr ⟨hs,ha⟩)
      rw [ite_eq_right hh.1.not_gt] at hp
      exact (hp.not_ge hh.2).elim
  rintro (⟨rfl,hh⟩ | ⟨⟨i,hi,rfl⟩,hp⟩)
  · exact (ready_sure h hg ht).mpr hh
  have hs : i ∈ F.labels := hS ▸ show i ∈ (S : Set ℕ) from hA hi
  rw [ready_point h hg hs,ite_eq_left (hw.1 i hi)]
  exact hp


theorem late_first {E : Set Event} (hf : E.Finite) (hi : E.InjOn Prod.fst)
    (ht : t ∈ Ico 0 1) (hl : ∀ e ∈ E, t ≤ e.1) : t ≤ (first E).1 := by
  rcases E.eq_empty_or_nonempty with rfl | hn
  · simp [first,firstIn,expiry]
    linarith [ht.2]
  obtain ⟨e,he,hmin⟩ := exists_min_image _ Prod.fst hf hn
  rw [PS.Slots.first_eq_of_inj hi ⟨he,hmin⟩]
  exact hl e he

theorem v_eq (hA : ↑A ⊆ F.labels) (s : ℝ) :
    F.E.ordinary.v A s = F.E.G.v A s := by
  have he : F.E.ordinary.subset A s = F.E.G.subset A s := by
    have hh : F.E.ordinary.active ∩ (A : Set ℕ) = F.E.G.active ∩ (A : Set ℕ) :=
      (inter_eq_self_of_subset_right hA).trans (active hA s).symm
    unfold Game.subset
    rw [hh]
    rfl
  rw [Game.v,Game.v,he]

theorem diff_slice (h : F.base) (hg : Good F t w) (hS : ↑S = F.labels) (hA : A ⊆ S)
    (ht : t ∈ Ico 0 1) (hw : w ∈ slice S A t (earlier F t)) :
    diff F t w = delta F A t (view A w) := by
  have hr := ready_slice h hg hS hA ht hw
  have hl (e : Event) (he : e ∈ ready F t w) : t ≤ e.1 := by
    rcases (hr _).mp he with ⟨rfl,_⟩ | he'
    · exact le_rfl
    obtain ⟨j,rfl⟩ := he'.1
    exact (hw.1 _ j.property).le
  have hn := late_first (ready_fin h hg) (ready_inj hg) ht hl
  have hs : ↑A ⊆ F.labels := by rw [← hS]; exact Finset.coe_subset.mpr hA
  unfold diff better branch
  rw [time_clock]
  change (if (first (ready F t w)).1 < t then _ else _) - _ = _
  rw [ite_eq_right hn.not_gt]
  simp only [time_clock]
  rw [pending_slice hS hA hw,rem_eq (Ico_subset_Icc_self ht),v_eq hs]
  unfold delta
  congr 1
  change F.E.G.score (first (ready F t w)) = _
  split
  next hh =>
    have hm : firstIn (ready F t w) (sure F t) := ⟨(ready_sure h hg ht).mpr hh,hl⟩
    rw [PS.Slots.first_eq_of_inj (ready_inj hg) hm]
    simp [Game.score,sure,elapsed,amount,rate_one h,bonus_zero h,min_eq_right ht.2.le,add_comm]
  next hh =>
    have he : ready F t w = possible F (offers A (view A w)) := by
      ext e
      simp only [hr e,hh,and_false,false_or]
    rw [he]
    rfl

theorem uncovered (h : F.base) (hg : Good F t w) (hS : ↑S = F.labels)
    (hn : ∀ A ⊆ S, w ∉ slice S A t (earlier F t)) : diff F t w = 0 := by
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
  unfold diff better branch
  rw [time_clock]
  change (if (first (ready F t w)).1 < t then _ else _) - _ = _
  rw [ite_eq_left hlt,sub_self]

theorem partition (h : F.base) (hg : Good F t w) (hS : ↑S = F.labels) :
    diff F t w =
      ∑ A ∈ S.powerset, (slice S A t (earlier F t)).indicator (diff F t) w := by
  by_cases hn : ∀ A ⊆ S, w ∉ slice S A t (earlier F t)
  · rw [uncovered h hg hS hn]
    exact (Finset.sum_eq_zero fun A hA => indicator_of_notMem
      (hn A (Finset.mem_powerset.mp hA)) _).symm
  push Not at hn
  obtain ⟨A,hA,hw⟩ := hn
  rw [Finset.sum_eq_single_of_mem A (Finset.mem_powerset.mpr hA),indicator_of_mem hw]
  intro B hB hne
  refine indicator_of_notMem (fun hb => hne ?_) _
  exact Finset.coe_injective ((pending_slice hS (Finset.mem_powerset.mp hB) hb).symm.trans
    (pending_slice hS hA hw))

end Info
end Sharp.Fixed.Gain
