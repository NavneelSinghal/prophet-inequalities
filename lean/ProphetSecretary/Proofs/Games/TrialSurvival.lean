module

public import ProphetSecretary.Proofs.Games.TrialSurvivalPath
public import ProphetSecretary.Proofs.Extremal
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Sharp.Cloud
namespace Sharp.PS.Survival
open Game
variable {G : Game} {B t : ℝ}

/-! lift.tex:51–94. With positive running rewards and a nonnegative
expiry bonus, only positive offers can be eligible. Their finiteness
ensures that any nonempty set of eligible offers has a first member
almost surely. Removing a label can only increase rejection prices. -/

theorem reaches (h : G.bounded B) (hf : G.finiteCount) (he : 0 ≤ G.bonus) :
    ∀ᵐ w ∂G.sample, G.picked w = expiry → G.H 0 1 w := by
  filter_upwards [finite_above h le_rfl hf,times_distinct h,times_ae h] with w hw hi ht hx
  let E := eligible G.optimal 0 (G.events w)
  have hsub : E ⊆ {e ∈ G.events w | 0 < amount e} := by
    rintro e ⟨hem,hp⟩
    refine ⟨hem,lt_of_le_of_lt ?_ hp⟩
    have hs : remaining e ∈ Icc (0:ℝ) 1 :=
      ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
    refine le_trans ?_ (wait_le_V (bounded_subset h _ hs))
    exact add_nonneg (mul_nonneg hs.1 h.2.1) he
  simp only [H,true_or,sep_true]
  intro a ha
  obtain ⟨b,hb,hmin⟩ := exists_min_image E Prod.fst (hw.subset hsub) ⟨a,ha⟩
  have heq : first E = b :=
    Slots.first_eq_of_inj (hi.mono (show E ⊆ G.events w from fun _ hx => hx.1)) ⟨hb,hmin⟩
  have hbe : b = expiry := heq.symm.trans hx
  have hm := (ht b hb.1).2
  rw [hbe] at hm
  norm_num [expiry] at hm

theorem expiry_le (h : G.bounded B) (hf : G.finiteCount) (he : 0 ≤ G.bonus) (j : ℕ) :
    G.expiryProb ≤ G.α j := by
  have := sample_prob h
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [reaches h hf he] with w hw hx
  rintro a ⟨⟨ha,_⟩,hp⟩
  refine hw hx a ⟨⟨ha,.inl rfl⟩,lt_of_le_of_lt ?_ hp⟩
  have hs : remaining a ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  refine v_mono h hs ?_
  rintro i ⟨hi,hj,hl⟩
  exact ⟨hi,hj,fun b hb => hl b ⟨⟨hb.1.1,.inl rfl⟩,hb.2⟩⟩

/-- Preimages of arbitrary sets under the coupled sample have outer
measure at most their original measure. Applying this bound to the
rectangle of surviving paths and pending sets suffices here. -/
theorem conditional (h : G.bounded B) (j : ℕ) (ht : t ∈ Icc 0 1) (A : Set (ℕ → Bool)) :
    G.α j * prob G.sample (fun w => G.observedPending j t w ∈ A) ≤
      prob G.sample (fun w => G.observedPending j t w ∈ A ∧ G.H j t w) := by
  have := sample_prob h
  let D := {w | G.observedPending j t w ∈ A}
  let U := {w | G.observedPending j t w ∈ A ∧ G.H j t w}
  change G.α j * G.sample.real D ≤ G.sample.real U
  rcases ht.1.eq_or_lt with h0 | h0
  · have ha : G.α j ≤ 1 := (measureReal_mono (subset_univ _)).trans (by simp)
    refine le_trans (mul_le_of_le_one_left measureReal_nonneg ha)
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    filter_upwards [times_ae h] with w hw hd
    exact ⟨hd,fun e he => h0 ▸ (hw _ he.1.1).1.le⟩
  have ht' : t ∈ Ioc 0 1 := ⟨h0,ht.2⟩
  let R := {w | G.H j 1 w}
  change G.sample.real R * G.sample.real D ≤ _
  rw [← measureReal_prod_prod]
  refine ENNReal.toReal_mono (measure_ne_top _ _)
    (le_trans (measure_mono_ae ?_) ((path_map h ht').measure_preimage_le U))
  filter_upwards [(measurePreserving_fst (ν := G.sample)).quasiMeasurePreserving.ae
    (times_ae h)] with z hz hmem
  refine ⟨?_,path_reaches h ht' hz z.2 j hmem.1⟩
  rw [pending_path hz ht']
  exact hmem.2

end Sharp.PS.Survival

namespace Sharp.PS

theorem survival_verified (G : Game) (hb : ∃ B, G.bounded B) (_hJ : G.J = 1)
    (hν : G.finiteCount) (he : 0 ≤ G.bonus) (j : ℕ) (_hj : j ∈ G.indices)
    (t : ℝ) (ht : t ∈ Icc 0 1) :
    G.expiryProb ≤ G.α j ∧ (G.Extremal → G.expiryProb = 1-c) ∧
    ∀ A : Set (ℕ → Bool), MeasurableSet A →
      G.α j * prob G.sample (fun ω => G.observedPending j t ω ∈ A) ≤
        prob G.sample (fun ω => G.observedPending j t ω ∈ A ∧ G.H j t ω) := by
  obtain ⟨B,h⟩ := hb
  exact ⟨Survival.expiry_le h hν he j,fun hx => (calibration G hx).2.2.2.2.2.1,
    fun A _ => Survival.conditional h j ht A⟩

end Sharp.PS
