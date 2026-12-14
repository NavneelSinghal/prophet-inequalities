module

public import ProphetSecretary.Proofs.Fixed.InformationPost
public import ProphetSecretary.Proofs.Games.Early
public import ProphetSecretary.Proofs.Games.NextLabels
public import ProphetSecretary.Proofs.Games.LocalFiniteness
public import ProphetSecretary.Proofs.Games.SlotsTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Classical Sharp.Cloud
namespace Sharp.Fixed.Gain
open Loss Reduction Game

variable {F : Reduction} {A S : Finset ℕ} {s t B : ℝ} {i : ℕ}

/-- The first positive offer formula (ps/cap.tex:59). -/
def FirstOffer : Prop :=
  ∀ E : Normal, E.G.finiteUnit → ∀ S ⊆ E.G.active, ∀ s ∈ Ioc (0:ℝ) 1,
    0 ≤ E.d → (∀ᵐ y ∂E.G.ν, E.d ≤ y) →
    (∀ i ∈ S, E.pᵢ i < 1 ∧ ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d ≤ y) →
    let H := E.G.subset S s
    let w := H.value firstPositive
    w-E.d = (E.generating S s 1)⁻¹ * (E.B S s-E.d) ∧
    pos (E.d-H.V) = pos (E.d-w)

namespace Info

theorem inv_gen (h : F.base) (hA : ↑A ⊆ F.labels) (s : ℝ) :
    (F.E.generating A s 1)⁻¹ = qA F A := by
  unfold Normal.generating
  rw [finite_label_prod A.finite_toSet (fun i => 1+F.E.odds i*1)]
  simp [Normal.γ,h.2.1,qA,← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  have hn := (sub_pos.mpr (success_mem h (hA hi)).2).ne'
  unfold Normal.odds
  rw [inv_eq_iff_eq_inv]
  field_simp
  ring

theorem pos_scale {q : ℝ} (hq : 0 ≤ q) (x : ℝ) : pos (q*x) = q*pos x := by
  simp [pos,mul_max_of_nonneg _ _ hq]

theorem advantage_lower (hfirst : FirstOffer) (h : F.base) (hr : Regular F)
    (hA : ↑A ⊆ F.labels) (ht : t ∈ Ico 0 1) :
    qA F A * payoff F (decide (1-t ≤ F.a)) (1-t) A ≤ advantage F A t := by
  obtain ⟨B,hB⟩ := h.1.1.1
  let H := F.E.G.subset A (1-t)
  have hH := bounded_subset hB A (Ioc_subset_Icc_self (s_mem ht))
  have hc : H.finiteCount :=
    lt_of_le_of_lt (F.E.G.intensity_subset A (Ioc_subset_Icc_self (s_mem ht)) _) h.1.2.2
  have hw : H.value firstPositive ≤ H.V := value_le_V hH (legal_firstPositive hH hc)
  have hv : H.value (post F t) ≤ H.V := value_le_V hH (post_legal h hr A ht)
  have hq : 0 ≤ qA F A := Finset.prod_nonneg fun _ hi =>
    (sub_pos.mpr (success_mem h (hA hi)).2).le
  obtain ⟨he,hp⟩ := hfirst F.E h.1 A (fun _ hi => (hA hi).1) (1-t) (s_mem ht)
    (d_pos h).le (by simp [h.2.1]) (fun i hi => ⟨(success_mem h (hA hi)).2,by
      filter_upwards [(h.2.2.2.2.2.2.2.2.2.2 i (hA hi)).2.1] with y hy
      exact hy.imp_right LT.lt.le⟩)
  change H.value firstPositive - F.d = _ * (F.E.B _ _ - F.d) at he
  rw [inv_gen h hA,b_eq h] at he
  change pos (F.d-H.V) = pos (F.d-H.value firstPositive) at hp
  unfold advantage payoff
  change _ ≤ max F.d H.V - _
  by_cases hh : 1-t ≤ F.a
  · simp only [decide_eq_true hh,ite_true,ite_eq_left hh]
    rw [← pos_scale hq,← he]
    exact max_le (sub_le_sub (hw.trans (le_max_right _ _)) le_rfl)
      (sub_nonneg.mpr (le_max_left _ _))
  simp only [decide_eq_false hh,Bool.false_eq_true,ite_false,ite_eq_right hh]
  have hn : F.d-H.value firstPositive = qA F A * (F.d-b F (1-t) A) := by
    rw [← neg_sub,he,← mul_neg,neg_sub]
  rw [← pos_scale hq,← hn,← hp]
  exact max_le (sub_le_sub (le_max_left _ _) hv) (sub_nonneg.mpr (hv.trans (le_max_right _ _)))

end Info
end Sharp.Fixed.Gain
