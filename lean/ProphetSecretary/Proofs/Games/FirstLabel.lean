module

public import ProphetSecretary.Proofs.Games.FirstLabelBase
public import ProphetSecretary.Proofs.Games.FirstReach
import Mathlib.Tactic.Ring

/-! The generating function formula for one label in ps/cap.tex. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.First
open Game

variable {E : Normal} {S : Set ℕ} {s : ℝ} {i : ℕ}

private theorem mark_excess (h : Offer (E.G.law i)) :
    (∫ x in Ioi 0, x-E.d ∂E.G.law i) = E.pᵢ i * (E.mean i - E.d) := by
  have := h.1
  by_cases hp : E.pᵢ i = 0
  · have hm := (measureReal_eq_zero_iff (measure_ne_top (E.G.law i) (Ioi 0))).mp hp
    rw [hp,zero_mul,Measure.restrict_eq_zero.mpr hm,integral_zero_measure]
  have hid : Integrable (fun x => x) (E.G.law i) := h.2.2
  have he : (∫ x in Ioi 0, x ∂E.G.law i) = ∫ x, x ∂E.G.law i := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [h.2.1] with x hx
    exact fun hn => le_antisymm (le_of_not_gt hn) hx
  rw [integral_sub hid.integrableOn (integrable_const _),he,setIntegral_const,smul_eq_mul,
    Normal.mean,mul_sub,mul_div_cancel₀ _ hp]
  rfl

private theorem survival_without (h : E.G.finiteUnit) (hS : S ⊆ E.G.active)
    (hs : s ∈ Ioc 0 1)
    (hl : ∀ i ∈ S, E.pᵢ i < 1 ∧ ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d ≤ y)
    (hi : i ∈ S) :
    let R := (E.G.subset S s).without (i+1)
    (∫ t, R.sample.real (reach R t) ∂uniform) =
      (E.generating S s 1)⁻¹ * (∫ z in (0:ℝ)..1, E.generating (S \ {i}) s z) / (1-E.pᵢ i) := by
  intro R
  have ht := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun t => R.sample.real (reach R t)) 1
  rw [sub_self,sub_zero,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one] at ht
  rw [uniform,← ht,intervalIntegral.integral_of_le zero_le_one,← integral_const_mul,
    ← integral_div]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  exact reach_without h hS hs hl ⟨hz.1.le,hz.2⟩ hi

theorem label_excess (h : E.G.finiteUnit) (hS : S ⊆ E.G.active)
    (hs : s ∈ Ioc 0 1)
    (hl : ∀ i ∈ S, E.pᵢ i < 1 ∧ ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d ≤ y)
    (hi : i ∈ S) :
    let F := E.G.subset S s
    (∫ z, if source (F.play firstPositive z) = i+1 then amount (F.play firstPositive z)-E.d
      else 0 ∂uniform.prod F.sample) =
    (E.generating S s 1)⁻¹ * (E.odds i * (E.mean i - E.d) *
      (∫ z in (0:ℝ)..1, E.generating (S \ {i}) s z)) := by
  intro F
  obtain ⟨B,hB⟩ := h.1.1
  have hs' : s ∈ Icc 0 1 := ⟨hs.1.le,hs.2⟩
  have hf : F.finiteCount := lt_of_le_of_lt (E.G.intensity_subset S hs' _) h.2.2
  have hi' : i ∈ F.active := ⟨hS hi,hi⟩
  rw [label_factor (bounded_subset hB S hs') hf hi' E.d, survival_without h hS hs hl hi,
    show F.law i = E.G.law i from rfl, mark_excess (hB.2.2.1 i (hS hi)).1,Normal.odds]
  ring

end Sharp.PS.First
