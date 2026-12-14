module

public import ProphetSecretary.Proofs.Games.TrialSurvivalMap
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Sharp.Cloud
namespace Sharp.PS.Survival
open Game
variable {G : Game} {B t : ℝ}

/-! Increasing the available time cannot decrease the continuation
price, by the policy comparison used for the slope lemma. This comparison
preserves the expiry payment, including when that payment is positive. -/
theorem time_mono (h : G.bounded B) (S : Set ℕ) :
    MonotoneOn (G.v S) (Ioc 0 1) := by
  intro s hs u hu hsu
  rcases hsu.eq_or_lt with rfl | hlt
  · exact le_rfl
  let F := G.subset S s
  have hf : F.bounded B := bounded_subset h S (Ioc_subset_Icc_self hs)
  have := sample_prob hf
  refine csSup_le ⟨_,wait,F.wait_legal,rfl⟩ ?_
  rintro _ ⟨r,hr,rfl⟩
  refine le_trans (le_add_of_nonneg_right ?_) (Thin.dilation h S hs ⟨hlt,hu.2⟩ hr)
  apply mul_nonneg (mul_nonneg (sub_nonneg.mpr hlt.le) h.2.1)
  apply integral_nonneg_of_ae
  filter_upwards [(measurePreserving_snd (μ := uniform)).quasiMeasurePreserving.ae
    (times_ae hf)] with z hz
  rcases F.play_mem_or_expiry r z with hp | hp
  · exact le_min zero_le_one (hz _ hp).1.le
  · rw [hp]
    norm_num [elapsed,expiry]

def valid (G : Game) (w : Sample) := ∀ e ∈ G.events w, e.1 ∈ Ioc (0:ℝ) 1

variable {w : Sample}

theorem pending_path (hw : valid G w) (ht : t ∈ Ioc 0 1) (j : ℕ) (u : Sample) :
    G.observedPending j t (path t (w,u)) = G.observedPending j t u := by
  funext i
  have hiff : i ∈ (G.without j).pending (path t (w,u)) t ↔ i ∈ (G.without j).pending u t := by
    refine and_congr_right fun hi => ?_
    have hi' : (w.1 i).1 ≤ 1 :=
      (hw (readEvent w (.inl i)) (Or.inl ⟨i,hi.1,rfl⟩)).2
    change t < compress t ((w.1 i).1,(u.1 i).1) ↔ _
    by_cases h : t < (u.1 i).1
    · simp [compress,h]
    · simp [compress,h,((mul_le_iff_le_one_right ht.1).mpr hi').not_gt]
  simp only [observedPending,hiff]

theorem early_ticket (ht : t ∈ Ioc 0 1) (u : Sample) {e : Event}
    (he : e ∈ G.events (path t (w,u))) (h : e.1 < t) :
    ∃ a ∈ G.events w, a.1 < 1 ∧ e = (t*a.1,a.2) := by
  obtain ⟨i,hi,rfl⟩ := mem_events.mp he
  have hv : G.visible w i := by
    rcases i with i | ⟨k,j⟩ <;> exact hi
  have he : readEvent (path t (w,u)) i =
      (compress t ((readEvent w i).1,(readEvent u i).1),(readEvent w i).2) := by
    rcases i with i | ⟨k,j⟩ <;> rfl
  rw [he] at h ⊢
  simp only [compress] at h ⊢
  split_ifs at h ⊢ with h'
  · exact (h'.not_ge h.le).elim
  exact ⟨_,mem_events.mpr ⟨i,hv,rfl⟩,(mul_lt_iff_lt_one_right ht.1).mp h,rfl⟩

theorem compressed_price (h : G.bounded B) (ht : t ∈ Ioc 0 1) (hw : valid G w)
    (u : Sample) (j : ℕ) {a : Event} (ha : a ∈ G.events w) (ha' : a.1 < 1) :
    let v := path t (w,u)
    let e : Event := (t*a.1,a.2)
    G.price {b ∈ {b ∈ G.events w | j = 0 ∨ source b ≠ j} | b.1 < a.1} a ≤
    G.price {b ∈ {b ∈ G.events v | j = 0 ∨ source b ≠ j} | b.1 < e.1} e := by
  intro v e
  have ha0 := (hw _ ha).1
  have he0 : 0 < e.1 := mul_pos ht.1 ha0
  have he1 : e.1 ≤ a.1 := mul_le_of_le_one_left ha0.le ht.2
  have hr {b : Event} (h0 : 0 < b.1) (h1 : b.1 < 1) : remaining b = 1-b.1 := by
    rw [remaining,min_eq_right (sub_le_self _ h0.le),max_eq_right (sub_nonneg.mpr h1.le)]
  rw [withheld_price,withheld_price,hr ha0 ha',hr he0 (he1.trans_lt ha')]
  have hs : 1-a.1 ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr ha',sub_le_self 1 ha0.le⟩
  have hu : 1-e.1 ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr (he1.trans_lt ha'),sub_le_self 1 he0.le⟩
  refine le_trans (time_mono h _ hs hu (sub_le_sub_left he1 1))
    (v_mono h (Ioc_subset_Icc_self hu) ?_)
  rintro i ⟨hi,hj,hl⟩
  refine ⟨hi,hj,hl.imp_right fun hle => ?_⟩
  change t*a.1 ≤ compress t ((w.1 i).1,(u.1 i).1)
  unfold compress
  split
  next hh => exact ((mul_le_iff_le_one_right ht.1).mpr ha'.le).trans hh.le
  next => exact mul_le_mul_of_nonneg_left hle ht.1.le

theorem path_reaches (h : G.bounded B) (ht : t ∈ Ioc 0 1) (hw : valid G w)
    (u : Sample) (j : ℕ) (hh : G.H j 1 w) : G.H j t (path t (w,u)) := by
  rintro e ⟨⟨he,hj⟩,hp⟩
  by_contra! hlt
  obtain ⟨a,ha,ha',rfl⟩ := early_ticket ht u he hlt
  exact ha'.not_ge (hh a ⟨⟨ha,hj⟩,(compressed_price h ht hw u j ha ha').trans_lt hp⟩)

end Sharp.PS.Survival
