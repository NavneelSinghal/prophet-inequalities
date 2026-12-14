module

public import ProphetSecretary.Proofs.Prices.ConditionalBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two clocks in ran.tex:857–867. The only possible equality at
the cutoff for a strictly stretched clock is at u = 1. This endpoint
has zero measure and can be dropped from both integrals. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Prices.Conditional
open PS PS.Flow

variable {E : Normal} {ξ u : ℝ} {S : State}

theorem stretch (h : E.valid) (hb : E.d < top E)
    (hS : (S : Set ℕ) ⊆ E.ordinary.active) (hξ : ξ ∈ Ioc 0 1) (hu : u ∈ Ioo 0 1) :
    let P := gamePlan E ξ ξ
    let Q := gamePlan E ξ (max ξ ((data E).σ E.a))
    P.accept S u = Q.accept S u ∧ Q.surplus S u ≤ P.surplus S u := by
  dsimp only
  rcases le_or_gt ((data E).σ E.a) ξ with hσ|hσ
  · simp [max_eq_left hσ]
  rw [max_eq_right hσ.le]
  have hs := scale_mem hξ (Ioo_subset_Ioc_self hu)
  have ht := hξ.1.trans hσ
  have he := cutoff_sub h hb ht hS hs
  have hl := fun i hi => labels h i (hS hi)
  have hn : 0 < ∫ z in (0:ℝ)..1, (shifted E).generating S (ξ*u) z := by
    refine lt_of_lt_of_le (b := ∫ _ in (0:ℝ)..1, (1:ℝ)) (by simp)
      (intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        (First.generating_integrable (unit h) hS hs hl) ?_)
    exact fun z hz => (First.generating_bounds (unit h) hS hs hl hz).1
  have hlo : (gamePlan E ξ ξ).B S u ≤ (gamePlan E ξ ((data E).σ E.a)).B S u := by
    rw [original_B,B_eq]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (sub_nonneg.mpr hσ.le) hu.1.le) hn.le)
  have hhi : (gamePlan E ξ ((data E).σ E.a)).B S u < E.a := by
    rw [B_eq]
    refine lt_of_lt_of_le (add_lt_add_right (mul_lt_mul_of_pos_right ?_ hn) _) he
    linarith only [mul_lt_of_lt_one_right ht hu.2]
  constructor
  · unfold Plan.accept Plan.eligible
    rw [gen_eq,gen_eq]
    change ind ((gamePlan E ξ ξ).B S u < E.a) * _ =
      ind ((gamePlan E ξ ((data E).σ E.a)).B S u < E.a) * _
    simp [ind,hlo.trans_lt hhi,hhi]
  · exact max_le_max (sub_le_sub_left hlo _) le_rfl

theorem Z_nonneg (h : E.valid) : 0 ≤ (data E).Z :=
  (div_nonneg (sigma_bounds h).1 (by norm_num : (0:ℝ) ≤ 2)).trans (sigma_bounds h).2

theorem relative_ratio (h : E.valid) (hb : E.d < top E)
    (hS : (S : Set ℕ) ⊆ E.ordinary.active) (hξ : ξ ∈ Ioc 0 1) :
    let P := gamePlan E ξ ξ
    (data E).Z * (∫ u in (0:ℝ)..1, average S P.accept u) ≤
      ∫ u in (0:ℝ)..1, average S P.surplus u := by
  intro P
  let Q := gamePlan E ξ (max ξ ((data E).σ E.a))
  have hp : P.Good S := gamePlan_good h hS hξ hξ.1.le
  have hq : Q.Good S := gamePlan_good h hS hξ (le_max_of_le_left hξ.1.le)
  have hg : Q.gen S 1 1 ≤ 1 + (1/E.q-1) := by
    unfold Q
    rw [gen_eq,mul_one]
    exact gen_bound h hS hξ
  have hr : (data E).σ E.a ≤ Q.r := (le_max_right _ _).trans
    (le_add_of_nonneg_right (mul_nonneg hξ.1.le (excess_nonneg h)))
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Z_nonneg h)) (le_trans
    (Plan.ratio hq hr (sigma_bounds h).1 (sigma_bounds h).2 (T_nonneg h) hg (mean_zero h)) ?_)
  · apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (Plan.R_int hp) (Plan.R_int hq)
    intro u hu
    exact avg_mono (Ioo_subset_Icc_self hu) (f := fun A => P.accept A u)
      (g := fun A => Q.accept A u) (fun _ hA =>
        (stretch h hb ((Finset.coe_subset.mpr hA).trans hS) hξ hu).1.le)
  · apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (Plan.A_int hq) (Plan.A_int hp)
    intro u hu
    exact avg_mono (Ioo_subset_Icc_self hu) (f := fun A => Q.surplus A u)
      (g := fun A => P.surplus A u) (fun _ hA =>
        (stretch h hb ((Finset.coe_subset.mpr hA).trans hS) hξ hu).2)

end Sharp.Prices.Conditional
