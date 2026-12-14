module

public import ProphetSecretary.Proofs.Prices.MovementMarginal
public import ProphetSecretary.Proofs.Prices.MovementSlope
public import ProphetSecretary.Proofs.Trials
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The first-positive offer used below the floor in ran.tex:611–633.
Write its value as running reward times expected duration, plus
each label's mean times the probability it is reached. The latter
is the expected duration with that label omitted. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Prices.Movement
open PS PS.Flow Game

variable {G : Game} {i : ℕ} {S : Finset ℕ} {s a : ℝ}

def firstValue (G : Game) (S : Finset ℕ) (s : ℝ) :=
  s*duration G S + ∑ j ∈ S, mean G j * duration G (S.erase j)

private theorem tsum_labels (S : Finset ℕ) (f : ℕ → ℝ) :
    (∑' j : ↥(S : Set ℕ), f j) = ∑ j ∈ S, f j := by
  rw [tsum_subtype (S : Set ℕ) f,tsum_eq_sum (s := S)]
  · exact Finset.sum_congr rfl fun _ hj => indicator_of_mem hj _
  · exact fun _ hj => indicator_of_notMem hj _

private theorem scale_duration (E : Normal) (h : E.G.finiteUnit) (hν : E.G.ν = 0)
    (hl : ∀ j ∈ E.G.active, E.pᵢ j < 1 ∧ ∀ᵐ y ∂E.G.law j, y = 0 ∨ E.d ≤ y)
    (hS : (S : Set ℕ) ⊆ E.G.active) (hs : s ∈ Ioc (0:ℝ) 1) :
    (E.generating S s 1)⁻¹ * (∫ z in (0:ℝ)..1, E.generating S s z) = duration E.G S :=
  (First.elapsed_eq (E := E) h hS hs (fun _ hj => hl _ (hS hj))).symm.trans
    (elapsed_eq_duration h hν hS hs)

theorem firstValue_eq (h : G.finiteUnit) (hν : G.ν = 0)
    (hl : ∀ j ∈ G.active, success G j < 1)
    (hS : (S : Set ℕ) ⊆ G.active) (hs : s ∈ Ioc (0:ℝ) 1) :
    (G.subset S s).value firstPositive = firstValue G S s := by
  let E : Normal := ⟨G,0,0⟩
  have he : E.d = 0 := rfl
  have hν' : E.G.ν = 0 := hν
  have hl' : ∀ j ∈ E.G.active, E.pᵢ j < 1 ∧ ∀ᵐ y ∂E.G.law j, y = 0 ∨ E.d ≤ y := by
    obtain ⟨B,hB⟩ := h.1.1
    exact fun j hj => ⟨hl j hj, (hB.2.2.1 j hj).1.2.1.mono fun _ hy => Or.inr hy⟩
  have hh := First.formula (E := E) h hS hs he.ge (by simp [hν'])
    (fun j hj => hl' j (hS hj))
  dsimp only at hh
  rw [he,sub_zero,sub_zero,Normal.B,he,hν',integral_zero_measure,add_zero,one_mul,
    tsum_labels S (fun j => E.odds j * (E.mean j - 0) *
      (∫ z in (0:ℝ)..1, E.generating (↑S \ {j}) s z)),mul_add, Finset.mul_sum,
    mul_left_comm _ s,scale_duration E h hν hl' hS hs] at hh
  refine hh.trans (congrArg (fun x => s*duration G S+x) (Finset.sum_congr rfl ?_))
  intro j hj
  obtain ⟨B,hB⟩ := h.1.1
  have hp := sub_pos.mpr (hl j (hS hj))
  have ho : E.odds j = success G j/(1-success G j) := rfl
  have he' : mean G j = success G j * E.mean j := mean_eq (hB.2.2.1 j (hS hj)).1
  have hfactor : 1+E.odds j*1 = (1-success G j)⁻¹ := by
    rw [ho]
    field_simp
    ring
  rw [First.generating_omit (E := E) h hS (fun i hi => hl' i (hS hi))
      (right_mem_Icc.mpr zero_le_one) hj s, hfactor, mul_inv_rev, inv_inv,
    ← Finset.coe_erase, he', ← scale_duration E h hν hl' (erase_sub hS j) hs, ho]
  field_simp
  ring

theorem firstValue_le (h : G.finiteUnit) (hν : G.ν = 0)
    (hl : ∀ j ∈ G.active, success G j < 1)
    (hS : (S : Set ℕ) ⊆ G.active) (hs : s ∈ Ioc (0:ℝ) 1) :
    firstValue G S s ≤ continuation G S s := by
  obtain ⟨B,hB⟩ := h.1.1
  have hb := bounded_subset hB S (Ioc_subset_Icc_self hs)
  have hc : (G.subset S s).finiteCount :=
    (G.intensity_subset S (Ioc_subset_Icc_self hs) _).trans_lt h.2.2
  rw [← firstValue_eq h hν hl hS hs]
  exact value_le_V hb (legal_firstPositive hb hc)

theorem firstValue_ge (h : G.finiteUnit) (hν : G.ν = 0) (ha : 0 < a)
    (hl : ∀ j ∈ G.active, success G j < 1 ∧ ∀ᵐ y ∂G.law j, y = 0 ∨ a ≤ y)
    (hS : (S : Set ℕ) ⊆ G.active) (hs : s ∈ Ioc (0:ℝ) 1)
    {x : ℝ} (hx : x ≤ a) (hv : x ≤ continuation G S s) :
    x ≤ firstValue G S s := by
  let E : Normal := ⟨G,a,0⟩
  have hh : pos (a - continuation G S s) = pos (a - (G.subset S s).value firstPositive) :=
    (PS.first_offer E h S hS s hs ha.le (by change ∀ᵐ y ∂G.ν, a ≤ y; simp [hν])
      (fun j hj => hl j (hS hj))).2
  rw [← firstValue_eq h hν (fun j hj => (hl j hj).1) hS hs]
  exact sub_le_sub_iff_left a |>.mp ((le_max_left _ _).trans
    (hh.ge.trans (max_le (sub_le_sub_left hv a) (sub_nonneg.mpr hx))))

end Sharp.Prices.Movement
