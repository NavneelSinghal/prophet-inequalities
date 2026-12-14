module

public import ProphetSecretary.Proofs.Games.Prize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Proposition at:universal. First reduce finite-rate games to finite games
with no stream. The only approximation input here is Lemma slots. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Universal
open Game

variable {G : Game} {B : ℝ} {ν : Law}

theorem labels (h : G.bounded B) (hf : G.active.Finite)
    (hν : G.ν = 0) (hj : G.J = 0) (hb : G.bonus = 0) : c * G.P ≤ G.V := by
  let : Fintype G.active := hf.fintype
  let n := Fintype.card G.active
  let a : Fin n ↪ ℕ := (Fintype.equivFin G.active).symm.toEmbedding.trans (Function.Embedding.subtype _)
  let X : Family n := fun i => G.law (a i)
  have he : G.active = range a := by
    ext x
    constructor
    · intro hx
      exact ⟨Fintype.equivFin G.active ⟨x,hx⟩,by simp [a]⟩
    · rintro ⟨i,rfl⟩
      exact ((Fintype.equivFin G.active).symm i).property
  have hr : Clocks.Realizes G X a := ⟨he,fun _ => rfl,hν⟩
  have ho : ∀ i, Offer (X i) := fun i => (h.2.2.1 (a i) (he.symm ▸ mem_range_self i)).1
  by_cases hp : 0 < G.P
  · have hn : 0 < n := by
      by_contra hn
      have hn' := Nat.eq_zero_of_not_pos hn
      have hag : G.active = ∅ := by
        rw [he]
        exact range_eq_empty_iff.mpr (by simp [hn'])
      have hz := Game.M_zero_ae h hν (fun i hi => by simp [hag] at hi)
      rw [P,hj,integral_congr_ae hz] at hp
      simp at hp
    rw [Clocks.value_eq h hr hj hb ho,Clocks.prophet_eq h hr ho,hj,zero_add]
    rw [Clocks.prophet_eq h hr ho,hj,zero_add] at hp
    exact (le_div_iff₀ hp).mp ((Finite.c_le_psAt n hn).trans (Finite.psAt_le X ⟨hn,ho,hp⟩))
  · have hc : 0 ≤ c := le_trans (by norm_num : (0:ℝ) ≤ 1/2) Finite.half_c
    have hu := wait_le_V h
    rw [hj,hb,add_zero] at hu
    exact (mul_nonpos_of_nonneg_of_nonpos hc (not_lt.mp hp)).trans hu


def Estimate := ∀ (F : Game) (ν : Law) (B : ℝ), F.bounded B → positiveMarks ν B →
    F.J = 0 → F.bonus = 0 → Slots.online_bound F ν B

theorem no_running (hs : Estimate) (h : G.bounded B) (hf : G.active.Finite)
    (hν : positiveMarks G.ν B) (hj : G.J = 0) (hb : G.bonus = 0) : c * G.P ≤ G.V := by
  let F : Game := {G with ν := 0}
  have hw : F.bounded B := by
    refine ⟨h.1,h.2.1,h.2.2.1,by simp [F],by simp [F],fun x hx => ?_⟩
    refine lt_of_le_of_lt ?_ (h.2.2.2.2.2 x hx)
    simp only [F,intensity,zero_add,add_apply]
    exact le_add_self
  have hlim := (Slots.error_tendsto B (G.ν.real univ)).const_add G.V
  rw [add_zero] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop 1] with m hm
  let L := F.slots m m G.ν
  have hh : F.addStream (ENNReal.ofReal ((m:ℝ)/m) • G.ν) = G := by
    simp [F,addStream,div_self (show (m:ℝ) ≠ 0 by positivity)]
  have he := hs F G.ν B hw hν hj hb m m hm le_rfl
  rw [hh] at he
  have hl : L.active.Finite := (finite_Iio m).union (hf.image _)
  have hc : c * L.P ≤ L.V := labels (bounded_slots hw hν hm m) hl rfl hj hb
  have hmap : G.sample.map G.M = L.sample.map L.M := by
    simpa only [hh] using Slots.maximum_eq hw hν m m hm
  have hi (H : Game) : (∫ x, x ∂H.sample.map H.M) = ∫ ω, H.M ω ∂H.sample :=
    integral_map H.measurable_M.aemeasurable measurable_id.aestronglyMeasurable
  have hP : L.P = G.P := by
    rw [P,P,← hi,← hi,hmap]
    rfl
  rw [hP] at hc
  change |G.V - L.V| ≤ _ at he
  exact hc.trans (by linarith only [(abs_le.mp he).1])

theorem finite_rate (hs : Estimate) (h : G.bounded B) (hf : G.active.Finite)
    (hν : positiveMarks G.ν B) (hb : G.bonus = 0) : c * G.P ≤ G.V := by
  let F : Game := {G with J := 0}
  have hw : F.bounded B := ⟨h.1,le_rfl,h.2.2⟩
  have hc : 0 ≤ c := le_trans (by norm_num : (0:ℝ) ≤ 1/2) Finite.half_c
  apply Prize.comparison hw rfl hb h.2.1 hc
  intro H hBH
  have hH := h.1.trans_lt hBH
  exact no_running hs (bounded_addStream (Prize.widen hw hBH.le) (Prize.marks_pos G.J hH))
    hf (Prize.augmented hν hBH.le _ hH) rfl hb


end Sharp.PS.Universal
