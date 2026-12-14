module

public import ProphetSecretary.Prices
public import ProphetSecretary.Proofs.Games.TrialContactLaw
public import ProphetSecretary.Proofs.Finite.Clocks
import Mathlib.Tactic.Linarith

/-! The two deterministic continuations used in ran.tex:153–165. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Area
open Game PS

variable {E : Normal} {x t : ℝ} {S : Set ℕ}

private theorem zero_value (h : E.valid) : E.G.v ∅ 0 = 0 := by
  let R := E.G.subset ∅ 0
  have hr : R.bounded 0 := by simp [R,Game.subset,bounded,intensity]
  have hl := wait_le_V hr
  have hu := Game.V_upper hr
  have hj : R.J = 0 := zero_mul _
  have hb' : R.bonus = 0 := h.1.1.2.1
  rw [hb',hj,add_zero] at hl
  rw [hb',hj,abs_zero,add_zero,add_zero] at hu
  exact le_antisymm hu hl

private theorem no_income {F : Game} {B : ℝ} (h : F.bounded B) (hb : F.bonus = 0)
    (hj : F.J = 0) : F.V ≤ ∫ w, F.M w ∂F.sample := by
  have := sample_prob h
  have mp := measurePreserving_snd (μ := uniform) (ν := F.sample)
  rw [← integral_pull mp F.measurable_M]
  refine csSup_le ⟨_,wait,F.wait_legal,rfl⟩ ?_
  rintro _ ⟨r,hr,rfl⟩
  apply integral_mono_ae (integrable_score h hr) ((integrable_M h).comp_snd _)
  filter_upwards [mp.quasiMeasurePreserving.ae (amounts_bounded h)] with z hz
  change F.score (F.play r z) ≤ F.M z.2
  rw [score,hb,hj,zero_mul,zero_mul,add_zero,add_zero]
  rcases F.play_mem_or_expiry r z with hp | hp
  · exact Cut.mem_event_le hz h.1 hp
  rw [hp]
  exact F.M_nonneg _

theorem limit_all (h : E.valid) : E.G.v E.ordinary.active 0 ≤ E.Mo := by
  let F := E.G.subset E.ordinary.active 0
  have hf : F.bounded E.G.V := bounded_subset h.2.2.2.1 _ ⟨le_rfl,zero_le_one⟩
  have ha : F.active = E.ordinary.active := inter_eq_right.mpr (fun _ hi => hi.1)
  have ho : E.ordinary.bounded E.G.V := bounded_without h.2.2.2.1 1
  have := sample_prob ho
  have := clocks_prob ho
  have := batches_prob ho
  have := batches_prob hf
  let U := Measure.infinitePi F.batches
  have mp : MeasurePreserving (Prod.map Prod.fst id) (E.ordinary.sample.prod U) F.sample := by
    change MeasurePreserving _ _ ((Measure.infinitePi F.clocks).prod U)
    rw [show F.clocks = E.ordinary.clocks by funext i; simp only [clocks,ha]; rfl]
    exact measurePreserving_fst.prod (MeasurePreserving.id U)
  have mq := measurePreserving_fst (μ := E.ordinary.sample) (ν := U)
  refine (no_income hf h.1.1.2.1 (zero_mul _)).trans ?_
  change _ ≤ ∫ w, E.ordinary.M w ∂E.ordinary.sample
  rw [← integral_pull mp F.measurable_M,← integral_pull mq E.ordinary.measurable_M]
  refine integral_mono_ae ((mp.integrable_comp F.measurable_M.aestronglyMeasurable).mpr
    (integrable_M hf)) ((integrable_M ho).comp_fst _) ?_
  have hz : F.ν = 0 := by simp [F,Game.subset]
  filter_upwards [mp.quasiMeasurePreserving.ae (Clocks.empty_stream hf hz),
    mq.quasiMeasurePreserving.ae (amounts_bounded ho)] with z hs hu
  refine M_le_of_forall (E.ordinary.M_nonneg z.1) ?_
  intro e he
  rw [events,hs,image_empty,union_empty,ha] at he
  exact Cut.mem_event_le hu ho.1 (Or.inl he)

private theorem full_value (h : E.valid) : top E < E.G.v E.ordinary.active 1 := by
  have hi : 0 ∈ E.G.active := h.2.2.2.2.2.2.2.1
  have := (h.2.2.2.1.2.2.1 0 hi).1.1
  have hp : 0 < E.G.law 0 (Ioi 0) := by
    have hu : ∀ᵐ y ∂E.G.law 0, 0 < y := h.2.2.2.2.2.2.2.2.1
    by_contra! hz
    obtain ⟨y,hy,hy'⟩ := (hu.and (measure_eq_zero_iff_ae_notMem.mp (nonpos_iff_eq_zero.mp hz))).exists
    exact hy' hy
  obtain ⟨b,hb,hu⟩ := h.2.2.2.2.2.2.1 0 hi hp
  have he : E.ordinary.active = E.G.active \ {0} := by
    ext i
    simp [Normal.ordinary,without]
  rw [he]
  refine lt_of_le_of_lt (csSup_le (Cal.support_ae (E.G.law 0)).exists ?_) hb
  intro y hy
  exact Measure.support_subset_of_isClosed isClosed_Iic hu (Cal.support_iff.mp hy)

theorem inside (h : E.valid) (hx : E.d < x) (hxt : x ≤ top E) (hm : E.Mo < 1) :
    ∃ S ⊆ E.ordinary.active, ∃ t ∈ Ioo (0:ℝ) 1, E.G.v S (1-t) ∈ Ioo E.d x := by
  have he : ∃ S ⊆ E.ordinary.active, ∃ y ∈ Ioo E.d x, y ∈ Ioo (E.G.v S 0) (E.G.v S 1) := by
    rcases lt_or_ge E.d 1 with hd|hd
    · obtain ⟨y,hy,hy'⟩ := exists_between (lt_min hx hd)
      have hl := wait_le_V (bounded_subset h.2.2.2.1 ∅ (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩))
      change 1*E.G.J+E.G.bonus ≤ E.G.v ∅ 1 at hl
      rw [h.1.1.2.1,h.2.1,mul_one,add_zero] at hl
      refine ⟨∅,empty_subset _,y,⟨hy,(lt_min_iff.mp hy').1⟩,?_,(lt_min_iff.mp hy').2.trans_le hl⟩
      rw [zero_value h]
      exact h.2.2.2.2.2.2.2.2.2.2.2.1.trans hy
    obtain ⟨y,hy,hy'⟩ := exists_between hx
    exact ⟨_,Subset.rfl,y,⟨hy,hy'⟩,⟨(limit_all h).trans_lt ((hm.trans_le hd).trans hy),
      (hy'.trans_le hxt).trans (full_value h)⟩⟩
  obtain ⟨S,hS,y,hy,hy'⟩ := he
  obtain ⟨s,hs,he⟩ := intermediate_value_Ioo zero_le_one
    (Cut.continuous_v h.2.2.2.1 h.1.1.2.1 S) hy'
  refine ⟨S,hS,1-s,⟨sub_pos.mpr hs.2,sub_lt_self _ hs.1⟩,?_⟩
  rwa [sub_sub_cancel,he]

end Sharp.Prices.Area
