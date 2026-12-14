module

public import ProphetSecretary.Proofs.Games.FirstReachLaw
public import ProphetSecretary.Proofs.Games.FirstProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! No positive offer in the first fraction 1-z of the remaining horizon,
including the case of one omitted label, ps/cap.tex lines 90–102. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Sharp.Cloud
namespace Sharp.PS.First

variable {E : Normal} {S : Set ℕ} {s z : ℝ} {i : ℕ}

private theorem factor (hi : E.pᵢ i < 1) :
    1 + E.odds i * 1 = (1 - E.pᵢ i)⁻¹ := by
  have hn := (sub_pos.mpr hi).ne'
  rw [Normal.odds]
  field_simp
  ring

private theorem ratio (h : E.G.finiteUnit) (hS : S ⊆ E.G.active)
    (hl : ∀ i ∈ S, E.pᵢ i < 1 ∧ ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d ≤ y)
    (hz : z ∈ Icc 0 1) :
    (∏' i : S, (1 - (1-z)*E.pᵢ i)) =
      (∏' i : S, (1 + E.odds i*z)) / (∏' i : S, (1 + E.odds i*1)) := by
  have h1 := odds_prod h hS hl (right_mem_Icc.mpr zero_le_one)
  have hlo : 1 ≤ ∏' i : S, (1 + E.odds i*1) := by
    apply ge_of_tendsto h1.hasProd
    exact .of_forall fun _ => Finset.one_le_prod₀ fun i _ =>
      le_add_of_nonneg_right (mul_nonneg (odds_nonneg (hl _ i.property).1) zero_le_one)
  rw [← (odds_prod h hS hl hz).tprod_div₀ h1 (zero_lt_one.trans_le hlo).ne']
  refine tprod_congr fun i => ?_
  have hi := (hl i i.property).1
  have hn := (sub_pos.mpr hi).ne'
  rw [factor hi,div_inv_eq_mul,Normal.odds]
  field_simp
  ring

theorem reach_prob (h : E.G.finiteUnit) (hS : S ⊆ E.G.active)
    (hs : s ∈ Ioc 0 1)
    (hl : ∀ i ∈ S, E.pᵢ i < 1 ∧ ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d ≤ y)
    (hz : z ∈ Icc 0 1) :
    (E.G.subset S s).sample.real (reach (E.G.subset S s) (1-z)) =
      (E.generating S s 1)⁻¹ * E.generating S s z := by
  obtain ⟨B,hb⟩ := h.1.1
  have := subset_finite h S s
  have ht : 1-z ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hz.2,sub_le_self _ hz.1⟩
  have he : E.G.ν (Ioi 0) = E.G.ν univ := by
    apply measure_congr
    filter_upwards [(stream_pos h).2] with y hy
    exact ⟨fun _ => trivial,fun _ => hy⟩
  have hν : (E.G.subset S s).ν.real (Ioi 0) = s * E.γ := by
    rw [Game.subset,Measure.real,smul_apply,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hs.1.le,he]
    rfl
  rw [reach_law (Game.bounded_subset hb S ⟨hs.1.le,hs.2⟩) ht,hν]
  change (∏' i : ↥(E.G.active ∩ S), (1 - (1-z)*E.pᵢ i)) * _ = _
  rw [inter_eq_right.mpr hS,ratio h hS hl hz, Normal.generating,Normal.generating,
    show -((1-z)*(s*E.γ)) = -(s*E.γ*1) + s*E.γ*z by ring,exp_add,exp_neg,
    mul_inv_rev,div_eq_mul_inv]
  ring

theorem reach_without (h : E.G.finiteUnit) (hS : S ⊆ E.G.active)
    (hs : s ∈ Ioc 0 1)
    (hl : ∀ i ∈ S, E.pᵢ i < 1 ∧ ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d ≤ y)
    (hz : z ∈ Icc 0 1) (hi : i ∈ S) :
    ((E.G.subset S s).without (i+1)).sample.real
        (reach ((E.G.subset S s).without (i+1)) (1-z)) =
      (E.generating S s 1)⁻¹ * E.generating (S \ {i}) s z / (1-E.pᵢ i) := by
  have he : (E.G.subset S s).without (i+1) = E.G.subset (S \ {i}) s := by
    simp only [Game.without,Game.subset]
    congr 1
    ext j
    simp [and_assoc]
    exact fun hj _ _ => hj
  have hsub : S \ {i} ⊆ E.G.active := fun _ hj => hS hj.1
  rw [he,reach_prob h hsub hs (fun j hj => hl j hj.1) hz,
    generating_omit h hS hl (right_mem_Icc.mpr zero_le_one) hi s,
    factor (hl i hi).1,mul_inv_rev,inv_inv]
  have hn := (sub_pos.mpr (hl i hi).1).ne'
  field_simp

end Sharp.PS.First
