module

public import ProphetSecretary.Prices
public import ProphetSecretary.Proofs.Extremal
public import ProphetSecretary.Proofs.Games.TrialContactLaw
import Mathlib.Tactic.Linarith

/-! The distinguished support and the ordinary maximum in ran:area. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Area
open Game PS

variable {E : Normal} {x : ℝ}

theorem c_pos : 0 < c := (by norm_num : (0:ℝ) < 1/2).trans_le first_bound.1
theorem c_lt_one : c < 1 := first_bound.2.1.trans_lt (first_bound.2.2.trans (by norm_num))

theorem active (h : E.valid) : 0 ∈ E.G.active := h.2.2.2.2.2.2.2.1
theorem cal (h : E.valid) : E.G.calibrated := h.2.2.2.2.2.1
theorem bound (h : E.valid) : E.G.bounded E.G.V := h.2.2.2.1
theorem obound (h : E.valid) : E.ordinary.bounded E.G.V := bounded_without (bound h) 1
theorem D_prob (h : E.valid) : IsProbabilityMeasure E.D :=
  ((bound h).2.2.1 0 (active h)).1.1
theorem q_range (h : E.valid) : E.q ∈ Ioo (0:ℝ) 1 := h.2.2.2.2.2.2.2.2.2.2.1
theorem d_pos (h : E.valid) : 0 < E.d := h.2.2.2.2.2.2.2.2.2.2.2.1
theorem d_lt (h : E.valid) : E.d < E.a := h.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem d_support (h : E.valid) : supports E.D E.d := by
  have hp : 0 < E.p := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hd : 0 < E.D {E.d} := (ENNReal.toReal_pos_iff.mp hp).1
  intro ε hε
  exact hd.trans_le (measure_mono (singleton_subset_iff.mpr ⟨sub_lt_self _ hε,
    lt_add_of_pos_right _ hε⟩))

private theorem D_bdd (h : E.valid) : ∀ x, supports E.D x → x ≤ E.G.V := by
  have hb : ∀ᵐ x ∂E.D, x ≤ E.G.V := ((bound h).2.2.1 0 (active h)).2
  exact fun _ hx => Measure.support_subset_of_isClosed isClosed_Iic hb (Cal.support_iff.mp hx)

theorem top_support (h : E.valid) : supports E.D (top E) := by
  have hc : IsClosed {x | supports E.D x} := by
    simp_rw [Cal.support_iff]
    exact Measure.isClosed_support
  exact hc.csSup_mem ⟨_,d_support h⟩ ⟨E.G.V,fun x => D_bdd h x⟩

theorem D_le_top (h : E.valid) : ∀ᵐ x ∂E.D, x ≤ top E :=
  (Cal.support_ae _).mono fun _ hx => le_csSup ⟨E.G.V,fun x => D_bdd h x⟩ hx

theorem a_le (h : E.valid) (hx : E.d < x) (hs : supports E.D x) : E.a ≤ x := by
  have ha : ∀ᵐ y ∂E.D, y = E.d ∨ y ∈ Ioc E.a E.G.V :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have he : x ∈ {E.d} ∪ Ici E.a := Measure.support_subset_of_isClosed
    (isClosed_singleton.union isClosed_Ici)
    (ha.mono fun _ hy => hy.imp_right fun h' => h'.1.le) (Cal.support_iff.mp hs)
  exact he.resolve_left hx.ne'

theorem top_le (h : E.valid) : top E ≤ E.G.V := D_bdd h _ (top_support h)

theorem q_eq (h : E.valid) : (data E).q = E.q := by
  change exp (- -log E.q) = E.q
  rw [neg_neg,exp_log (q_range h).1]

theorem ordinary_gap (h : E.valid) : ∀ᵐ z ∂E.ordinary.sample, E.O z = 0 ∨ E.a ≤ E.O z := by
  have hb := obound h
  have he : ∀ᵐ z ∂E.ordinary.sample, ∀ e ∈ E.ordinary.events z,
      0 < amount e → E.a ≤ amount e := by
    refine amounts_ae (p := fun y => 0 < y → E.a ≤ y) hb (fun he => (lt_irrefl _ he).elim) ?_ ?_
    · intro k hk
      exact (Cal.support_ae (E.G.law k)).mono fun x hx hp =>
        Contact.lower h (j := k+1) (Or.inr ⟨k,hk,rfl⟩) hp hx
    · exact (Cal.support_ae E.G.ν).mono fun x hx hp => Contact.lower h (j := 0) (Or.inl rfl) hp hx
  filter_upwards [he,amounts_bounded hb] with z hw hu
  by_cases hl : E.a ≤ E.O z
  · exact Or.inr hl
  · refine Or.inl (le_antisymm (M_le_of_forall le_rfl ?_) (M_nonneg _ _))
    exact fun e he => le_of_not_gt fun hp =>
      hl ((hw e he hp).trans (Cut.mem_event_le hu hb.1 he))

theorem project (h : E.valid) :
    MeasurePreserving (Pending.project E.ordinary.active) E.G.sample E.ordinary.sample :=
  Pending.project_map (bound h) (fun _ hi => hi.1)

theorem rivals (E : Normal) (z : Sample) :
    E.G.rivals 1 z = E.O (Pending.project E.ordinary.active z) := by
  rw [Contact.rivals_eq]
  have he : E.ordinary.events (Pending.project E.ordinary.active z) = E.ordinary.events z := by
    unfold events
    have hl : (fun i => (((Pending.project E.ordinary.active z).1 i).1,i+1,
        ((Pending.project E.ordinary.active z).1 i).2)) '' E.ordinary.active =
        (fun i => ((z.1 i).1,i+1,(z.1 i).2)) '' E.ordinary.active :=
      image_congr fun i hi => by simp [Pending.project,Pending.mark,hi]
    rw [hl]
    rfl
  change E.ordinary.M z = E.ordinary.M _
  rw [Game.M,Game.M,he]

end Sharp.Prices.Area
