module

import all ProphetSecretary.Proofs.Games.NormalReady
import all ProphetSecretary.Proofs.Games.NormalUnitsFinite

public import ProphetSecretary.Proofs.Games.TrialRestoreODE
public import ProphetSecretary.Proofs.Games.TrialRestoreTangent
public import ProphetSecretary.Proofs.Games.TrialSurvival
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Sharp.Cloud Topology
namespace Sharp.PS.Restore
open Trial Flow
variable {G R F : Game} {σ : ℕ → Law} {B z s : ℝ} {S A : State}

/-! Compare the shifted old game R with the restored game F. A positive
mark at a restored trial adds its excess over F's rejection price.
A zero mark contributes no excess. -/

structure Data (G R F : Game) (σ : ℕ → Law) (B z : ℝ) : Prop where
  old : regular G B
  shifted : regular R B
  full : regular F B
  same : F.active = R.active
  base : F.active = G.active
  rate : R.J = F.J
  pos : 0 ≤ z
  law : ∀ j ∈ F.indices, ∀ v ≥ 0, gain (R.marks j) v = gain (G.marks j) (v+z)
  add : ∀ j ∈ F.indices, ∀ v ≥ 0, gain (F.marks j) v = gain (G.marks j) v + gain (σ j) v
  fin : ∀ j ∈ F.indices, IsFiniteMeasure (σ j)
  int : ∀ j ∈ F.indices, Integrable id (σ j)

theorem data_reg (h : G.finiteUnit) (hb : G.bounded B) : regular G B :=
  Normalize.regular_of_count h.1 (by rw [h.2.1]; exact zero_lt_one) hb h.2.2

theorem gain_add (μ ν : Law) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : Integrable id μ) (hn : Integrable id ν) (v : ℝ) :
    gain (μ+ν) v = gain μ v + gain ν v := by
  exact integral_add_measure ((hm.sub (integrable_const v)).sup (integrable_const 0))
    ((hn.sub (integrable_const v)).sup (integrable_const 0))

theorem data_of (h : G.restores F σ) (hr : R.finiteUnit) (ha : R.active = G.active)
    (hz : 0 ≤ z) (he : ∀ j ∈ G.indices, ∀ v ≥ 0,
      gain (R.marks j) v = gain (G.marks j) (v+z))
    (hi : ∀ j ∈ F.indices, Integrable id (σ j)) : ∃ B, Data G R F σ B z := by
  obtain ⟨B,hB⟩ := h.1.1.1
  obtain ⟨C,hC⟩ := h.2.1.1.1
  obtain ⟨D,hD⟩ := hr.1.1
  let M := max (max B C) D
  have hg : regular G M := data_reg h.1
    (Game.Prize.widen hB ((le_max_left B C).trans (le_max_left _ _)))
  have hf : regular F M := data_reg h.2.1
    (Game.Prize.widen hC ((le_max_right B C).trans (le_max_left _ _)))
  have hf' : F.indices = G.indices := by simp [Game.indices,h.2.2.1]
  have hs : ∀ j ∈ F.indices, IsFiniteMeasure (σ j) := by
    rw [hf']
    exact fun j hj => ⟨(h.2.2.2.2.1 j hj).1⟩
  refine ⟨M,hg,data_reg hr (Game.Prize.widen hD (le_max_right _ _)),hf,
    h.2.2.1.trans ha.symm,h.2.2.1,hr.2.1.trans h.2.1.2.1.symm,hz,by rw [hf'];exact he,
    ?_,hs,hi⟩
  intro j hj v hv
  have := hs j hj
  cases j with
  | zero =>
    have : IsFiniteMeasure G.ν := ⟨hg.2.2.2.1⟩
    rw [Game.marks,h.2.2.2.1]
    exact gain_add _ _ (stream_integrable hg) (hi _ hj) v
  | succ i =>
    have hfi : i ∈ F.active := by simpa [Game.indices] using hj
    have hgi : i ∈ G.active := h.2.2.1 ▸ hfi
    have ho := (hg.1.2.2.1 i hgi).1
    have ho' := (hf.1.2.2.1 i hfi).1
    have := ho.1
    have := ho'.1
    let μ := σ (i+1) univ • Measure.dirac (0:ℝ)
    have : IsFiniteMeasure μ := ⟨by
      simp only [μ,smul_apply,smul_eq_mul,measure_univ,mul_one];exact measure_lt_top _ _⟩
    have hm : Integrable id μ :=
      (integrable_dirac (f:=id) (by simp)).smul_measure (measure_ne_top _ _)
    have hh := gain_add _ _ ho.2.2 (hi _ hj) v
    rw [h.2.2.2.2.2 i hgi,gain_add _ μ ho'.2.2 hm] at hh
    have hz : gain μ v = 0 := by
      simp [gain,μ,integral_smul_measure,pos,max_eq_right (neg_nonpos.mpr hv)]
    rw [hz,add_zero] at hh
    exact hh

def bonus (z : ℝ) (n : ℕ) (s : ℝ) := z*(1-(1-s)^(n+1))
def cash (z : ℝ) (n : ℕ) : Trial.Field :=
  fun _ s => z * ((n:ℝ)+1) * (1-s)^n
def diffV (R F : Game) (z : ℝ) (n : ℕ) : Trial.Field :=
  fun S s => continuation R S s + bonus z n s - continuation F S s

theorem bonus_mem (hz : 0 ≤ z) (n : ℕ) (hs : s ∈ Icc 0 1) :
    bonus z n s ∈ Icc 0 z := by
  have hh := sub_nonneg.mpr hs.2
  exact ⟨mul_nonneg hz (sub_nonneg.mpr (pow_le_one₀ hh (sub_le_self 1 hs.1))),
    mul_le_of_le_one_right hz (sub_le_self _ (pow_nonneg hh _))⟩

theorem diffV_cont (h : Data G R F σ B z) (n : ℕ) (S : State) :
    ContinuousOn (diffV R F z n S) (Icc 0 1) :=
  ((Cut.continuous_v h.shifted.1 h.shifted.2.1 S).add
    (show ContinuousOn (bonus z n) (Icc 0 1) by unfold bonus; fun_prop)).sub
      (Cut.continuous_v h.full.1 h.full.2.1 S)

theorem diffV_zero (h : Data G R F σ B z) (n : ℕ) : diffV R F z n ∅ 0 = 0 := by
  simp [diffV,Normalize.at_zero h.shifted.2.1,Normalize.at_zero h.full.2.1,bonus]

theorem diffV_deriv (h : Data G R F σ B z) (n : ℕ) (hS : ↑S ⊆ F.active)
    (hs : s ∈ Ioo 0 1) :
    HasDerivAt (diffV R F z n S) (income R S s + cash z n S s - income F S s) s := by
  have hr : ↑S ⊆ R.active := by rw [← h.same];exact hS
  have hb : HasDerivAt (bonus z n) (cash z n S s) s := by
    refine (((((hasDerivAt_id' s).const_sub 1).fun_pow (n+1)).const_sub 1).const_mul z).congr_deriv ?_
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,cash]; ring
  exact ((hasDerivAt_income h.shifted hr (first_equation _ _ h.shifted S hr) hs).fun_add hb).fun_sub
    (hasDerivAt_income h.full hS (first_equation _ _ h.full S hS) hs)

