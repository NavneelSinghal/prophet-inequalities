module

public import ProphetSecretary.Proofs.Games.FirstProduct
public import ProphetSecretary.Proofs.Games.CutOptimal
public import ProphetSecretary.Proofs.Games.Early
public import ProphetSecretary.Proofs.Games.LocalFiniteness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.PS.First


/- The countable case of cap.tex:115–130. At B ≤ d the deficit in each
finite prefix is at least the deficit in the full game. The cut of the
full game is also a cut of that prefix, so its value is bounded by the
prefix's first-positive payoff. -/

variable {E : Normal}

theorem first_limit (h : E.G.finiteUnit) (hd : 0 ≤ E.d)
    (hν : ∀ᵐ y ∂E.G.ν, E.d ≤ y)
    (hfirst : ∀ S ⊆ E.G.active, ∀ s ∈ Ioc (0:ℝ) 1,
      (∀ i ∈ S, E.pᵢ i < 1 ∧ ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d ≤ y) →
      let F := E.G.subset S s
      F.value firstPositive-E.d = (E.generating S s 1)⁻¹*(E.B S s-E.d))
    (hfinite : ∀ S ⊆ E.G.active, ∀ s ∈ Ioc (0:ℝ) 1,
      (∀ i ∈ S, E.pᵢ i < 1 ∧ ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d ≤ y) →
      S.Finite → E.B S s ≤ E.d →
      let F := E.G.subset S s
      F.V ≤ F.value firstPositive)
    (S : Set ℕ) (hS : S ⊆ E.G.active) (s : ℝ) (hs : s ∈ Ioc 0 1)
    (hl : ∀ i ∈ S, E.pᵢ i < 1 ∧ ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d ≤ y) :
    let F := E.G.subset S s
    pos (E.d-F.V) = pos (E.d-F.value firstPositive) := by
  let F := E.G.subset S s
  obtain ⟨b,hb⟩ := h.1.1
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2⟩
  have hf : F.bounded b := Game.bounded_subset hb S hs'
  have hc : F.finiteCount := (E.G.intensity_subset S hs' _).trans_lt h.2.2
  have hw : F.value firstPositive ≤ F.V :=
    Game.value_le_V hf (Game.legal_firstPositive hf hc)
  have he := hfirst S hS s hs hl
  have hz : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hg := zero_lt_one.trans_le (generating_bounds h hS hs hl hz).1
  change pos (E.d-F.V) = pos (E.d-F.value firstPositive)
  rcases le_total (E.B S s) E.d with hlow|hhigh
  · have hv : F.V ≤ F.value firstPositive := by
      apply le_of_tendsto (Cut.V_tends hf h.1.2.1)
      refine Eventually.of_forall fun m => ?_
      let T := S ∩ Iio m
      have ht : T ⊆ S := inter_subset_left
      have hT := ht.trans hS
      have hlt := fun i hi => hl i (ht hi)
      have hft : T.Finite := (finite_Iio m).subset inter_subset_right
      have hB := B_mono h hS hs hd hν hl ht ⟨hs.1,le_rfl⟩
      have hG := generating_mono h hS hs hl ht ⟨hs.1,le_rfl⟩ hz hz
      have hgt := zero_lt_one.trans_le (generating_bounds h hT hs hlt hz).1
      have hcut : Cut.cut F m = Cut.cut (E.G.subset T s) m := by
        simp [Cut.cut,F,Game.subset,T,inter_assoc]
      rw [hcut]
      refine (Cut.V_le (Game.bounded_subset hb T hs') h.1.2.1 m).trans
        ((hfinite T hT s hs hlt hft (hB.trans hlow)).trans ?_)
      apply (sub_le_sub_iff_right E.d).mp
      rw [hfirst T hT s hs hlt,he]
      exact (mul_le_mul_of_nonneg_left (sub_le_sub hB le_rfl) (inv_nonneg.mpr hgt.le)).trans
        (mul_le_mul_of_nonpos_right (inv_anti₀ hgt hG) (sub_nonpos.mpr hlow))
    rw [le_antisymm hv hw]
  · have hw' : E.d ≤ F.value firstPositive :=
      sub_nonneg.mp (he.symm ▸ mul_nonneg (inv_nonneg.mpr hg.le) (sub_nonneg.mpr hhigh))
    rw [pos,pos,max_eq_right (sub_nonpos.mpr (hw'.trans hw)),
      max_eq_right (sub_nonpos.mpr hw')]

end Sharp.PS.First
