module

public import ProphetSecretary.Proofs.Prices.ConditionalBridge
public import ProphetSecretary.Proofs.Prices.ApproxFailure
public import ProphetSecretary.Proofs.Trials
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The inverse probability of no success and the first-offer comparison
at the ordinary lower endpoint, ran.tex:869–875. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Prices.Conditional
open PS PS.Flow

variable {E : Normal} {ξ u : ℝ} {S : State}

theorem fail_gen (h : E.valid) (hS : (S : Set ℕ) ⊆ E.ordinary.active) (ξ u : ℝ) :
    fail E.ordinary S (ξ*u) = ((gamePlan E ξ ξ).gen S u 1)⁻¹ := by
  have he : (∏' i : ↥(S : Set ℕ), (E.ordinary.law i).real {0}) =
      ∏ i ∈ S, (E.ordinary.law i).real {0} :=
    S.tprod_subtype (fun i => (E.ordinary.law i).real {0})
  rw [fail,he,Plan.gen,mul_inv,← Finset.prod_inv_distrib,← Real.exp_neg]
  congr 1
  · simp only [gamePlan,Normal.γ,shifted]
    congr 1
    ring
  apply Finset.prod_congr rfl
  intro i hi
  rw [Approx.atom_zero ((Area.obound h).2.2.1 i (hS hi)).1]
  change 1-(shifted E).pᵢ i = (1+(shifted E).odds i*1)⁻¹
  have hd := sub_pos.mpr (labels h i (hS hi)).1
  rw [Normal.odds,mul_one,← one_div,eq_div_iff]
  · field_simp
    ring
  · exact (add_pos_of_pos_of_nonneg zero_lt_one
      (First.odds_nonneg (labels h i (hS hi)).1)).ne'

theorem first (h : E.valid) (hS : (S : Set ℕ) ⊆ E.ordinary.active)
    (hξ : ξ ∈ Ioc 0 1) (hu : u ∈ Ioc 0 1) :
    let P := gamePlan E ξ ξ
    let x := E.ordinary.v S (ξ*u)
    let q := fail E.ordinary S (ξ*u)
    ind (x < E.a) / q = P.accept S u ∧ pos (E.a-x) / q = P.surplus S u := by
  intro P x q
  let w := (E.ordinary.subset S (ξ*u)).value firstPositive
  have hs := scale_mem hξ hu
  have hl := fun i hi => labels h i (hS hi)
  obtain ⟨hw,hv⟩ := PS.first_offer (shifted E) (unit h) S hS (ξ*u) hs (a_pos h).le (marks h) hl
  change w - E.a = ((shifted E).generating S (ξ*u) 1)⁻¹ *
    ((shifted E).B S (ξ*u)-E.a) at hw
  change pos (E.a-x) = pos (E.a-w) at hv
  rw [← gen_eq E ξ ξ,← original_B] at hw
  have hq : q = (P.gen S u 1)⁻¹ := fail_gen h hS ξ u
  have hg : 0 < P.gen S u 1 := zero_lt_one.trans_le
    (Plan.gen_ge (gamePlan_good h hS hξ hξ.1.le) hu.1.le zero_le_one)
  have hq' : 0 < q := hq.symm ▸ inv_pos.mpr hg
  have he : E.a-w = q * (E.a-P.B S u) := by
    rw [hq]
    change w-E.a = (P.gen S u 1)⁻¹ * (P.B S u-E.a) at hw
    linarith only [hw]
  rw [he] at hv
  have hh : pos (E.a-x) = q * pos (E.a-P.B S u) := by
    rw [hv,pos,pos,mul_max_of_nonneg _ _ hq'.le,mul_zero]
  have hi : x < E.a ↔ P.B S u < E.a := by
    have hp : ∀ t : ℝ, 0 < pos (E.a-t) ↔ t < E.a := by
      intro t
      simp [pos]
    rw [← hp x,← hp (P.B S u),hh,mul_pos_iff_of_pos_left hq']
  constructor
  · rw [hi,hq,div_inv_eq_mul]
    rfl
  · rw [hh,mul_div_cancel_left₀ _ hq'.ne']
    rfl

end Sharp.Prices.Conditional
