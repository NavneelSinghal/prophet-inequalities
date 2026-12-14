module

public import ProphetSecretary.Proofs.Games.CalLabelLaw
import Mathlib.Tactic.Ring

/-! Distribution functions of the maximum and of the best rival. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Floor
open Game

variable {G : Game} {B b y : ℝ} {i j : ℕ}

/-- Factor out label i even when some other labels have been excluded
from the maximum. All probabilities use the original sample law. -/
private theorem factor (h : G.bounded B) (hi : i ∈ G.active) {D : Game}
    (hi' : i ∈ D.active) (ha : D.active ⊆ G.active) (b : ℝ) :
    prob G.sample (fun w => D.M w ≤ b) =
      (G.law i).real (Iic b) * prob G.sample (fun w => D.rivals (i+1) w ≤ b) := by
  have := sample_prob h
  have := (h.2.2.1 i hi).1.1
  have mp := Cal.Label.put_map h hi
  have hm : MeasurableSet {w | D.M w ≤ b} := measurableSet_le D.measurable_M measurable_const
  have he : Cal.Label.put i ⁻¹' {w | D.M w ≤ b} =ᵐ[((G.law i).prod uniform).prod G.sample]
      (Iic b ×ˢ univ) ×ˢ {w | D.rivals (i+1) w ≤ b} := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (amounts_bounded h)] with z hz
    have hh : ∀ a ∈ D.events z.2, amount a ≤ B := by
      rintro a (⟨k,hk,rfl⟩|⟨p,hp,rfl⟩)
      · exact hz _ (.inl ⟨k,ha hk,rfl⟩)
      · exact hz _ (.inr ⟨p,hp,rfl⟩)
    have hx := (Cal.Label.fresh_max hi' z.1.1 z.1.2 z.2 hh h.1).1
    simp only [mem_preimage,mem_ofPred_eq,Cal.Label.put,hx,max_le_iff,
      mem_prod,mem_Iic,mem_univ,and_true]
  rw [prob,measureReal_def,← mp.measure_preimage hm.nullMeasurableSet,measure_congr he,
    Measure.prod_prod,Measure.prod_prod,measure_univ,mul_one,ENNReal.toReal_mul]
  rfl

theorem cdf_eq (h : G.bounded B) (hi : i ∈ G.active) :
    prob G.sample (fun w => G.M w ≤ b) =
      (G.law i).real (Iic b) * prob G.sample (fun w => G.rivals (i+1) w ≤ b) :=
  factor h hi hi (Subset.refl _) b

theorem cdf_ratio (h : G.bounded B) (hi : i ∈ G.active) (hj : j ≠ i+1) (hy : y ≤ b) :
    prob G.sample (fun w => G.rivals j w ≤ y) * (G.law i).real (Iic b) ≤
      prob G.sample (fun w => G.rivals j w ≤ b) * (G.law i).real (Iic y) := by
  have := sample_prob h
  have hr : G.rivals j = (G.without j).M := by
    cases j with
    | zero =>
      rw [show G.without 0 = G by simp [without]]
      funext w
      simp [rivals,M]
    | succ k => exact funext (Prophet.rivals_eq G k)
  have he := factor h hi (D := G.without j) ⟨hi,hj.symm⟩ (fun _ hk => hk.1)
  have hl : prob G.sample (fun w => (G.without j).rivals (i+1) w ≤ y) ≤
      prob G.sample (fun w => (G.without j).rivals (i+1) w ≤ b) :=
    measureReal_mono (fun _ hh => le_trans hh hy)
  rw [hr,he y,he b]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl measureReal_nonneg) measureReal_nonneg).trans_eq ?_
  ring

end Sharp.PS.Floor
