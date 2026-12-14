module

public import ProphetSecretary.Proofs.Games.TrialCutoffData
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A lower bound for B from the constant and linear terms of the
generating function, including the exponential factor from the stream. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Cutoff

variable {E : Normal} {δ s : ℝ} {S : Set ℕ}

private theorem linear (F : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ i ∈ F, 0 ≤ f i) :
    1 + ∑ i ∈ F, f i ≤ ∏ i ∈ F, (1+f i) := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih =>
    have hn := hf i (Finset.mem_insert_self _ _)
    have hm := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih hm) (add_nonneg zero_le_one hn))
    linarith only [mul_nonneg hn (Finset.sum_nonneg hm)]

private theorem generating_linear (h : E.valid) (hs : s ∈ Ioc (0:ℝ) 1) (F : Finset ℕ)
    (hF : ↑F ⊆ E.ordinary.active) (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) :
    1 + (s*E.γ + ∑ i ∈ F, E.odds i)*z ≤ E.generating F s z := by
  have ha := mul_nonneg (mul_nonneg hs.1.le (show 0 ≤ E.γ from measureReal_nonneg)) hz.1
  have ho (i : ℕ) (hi : i ∈ F) : 0 ≤ E.odds i * z :=
    mul_nonneg (First.odds_nonneg (labels h i (hF hi)).1) hz.1
  have hp := linear F (fun i => E.odds i*z) ho
  have he : E.generating F s z = exp (s*E.γ*z) * ∏ i ∈ F, (1+E.odds i*z) := by
    rw [Normal.generating,tprod_fintype]
    exact congrArg (exp (s*E.γ*z) * ·) (Finset.prod_coe_sort F (fun i => 1+E.odds i*z))
  rw [he]
  refine le_trans ?_ (mul_le_mul (add_one_le_exp _) hp
    (add_nonneg zero_le_one (Finset.sum_nonneg ho)) (exp_pos _).le)
  rw [add_mul,Finset.sum_mul]
  linarith only [mul_nonneg ha (Finset.sum_nonneg ho)]

private theorem integrated (h : E.valid) (hs : s ∈ Ioc (0:ℝ) 1) (F : Finset ℕ)
    (hF : ↑F ⊆ E.ordinary.active) :
    1 + (s*E.γ + ∑ i ∈ F, E.odds i)/2 ≤ ∫ z in (0:ℝ)..1, E.generating F s z := by
  let a := s*E.γ + ∑ i ∈ F, E.odds i
  have hi : IntervalIntegrable (fun z => a*z) volume (0:ℝ) 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun _ => (1:ℝ)) volume (0:ℝ) 1 :=
    intervalIntegrable_const
  have hu := First.generating_integrable (unit h) (S:=↑F)
    (fun _ hi => (hF hi).1) hs (fun j hj => labels h j (hF hj))
  refine le_trans (le_of_eq ?_) (intervalIntegral.integral_mono_on zero_le_one
    (hj.add hi) hu (generating_linear h hs F hF))
  rw [intervalIntegral.integral_add hj hi,intervalIntegral.integral_const_mul,
    integral_id,intervalIntegral.integral_const,smul_eq_mul]
  unfold a
  ring

private theorem integral_one (h : E.valid) (hs : s ∈ Ioc (0:ℝ) 1)
    (hS : S ⊆ E.ordinary.active) :
    1 ≤ ∫ z in (0:ℝ)..1, E.generating S s z := by
  have ha : S ⊆ E.G.active := fun _ hi => (hS hi).1
  have hl := fun i hi => labels h i (hS hi)
  have he : (∫ _ in (0:ℝ)..1, (1:ℝ)) = 1 := by simp
  refine he.ge.trans ?_
  exact intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
    (First.generating_integrable (unit h) ha hs hl)
    (fun _ hz => (First.generating_bounds (unit h) ha hs hl hz).1)

theorem lower_B (h : E.valid) (_hδ : δ ∈ Icc 0 (min E.d (1/2))) (hs : s ∈ Ioc 0 1)
    (hs' : E.d-δ ≤ s) (hS : S ⊆ E.ordinary.active) (F : Finset ℕ) (hF : ↑F ⊆ S) :
    s + s * stream E δ + ∑ i ∈ F, weight E δ i ≤ E.B S s := by
  refine le_trans ?_ (First.B_mono (unit h) (fun _ hi => (hS hi).1) hs (d_pos h).le
    (marks h) (fun j hj => labels h j (hS hj)) hF ⟨hs.1,le_rfl⟩)
  have ho := hF.trans hS
  have hn : 0 ≤ ∑ i ∈ F, E.odds i :=
    Finset.sum_nonneg fun i hi => First.odds_nonneg (labels h i (ho hi)).1
  let a := ∫ y, y-E.d ∂E.G.ν
  have ha : 0 ≤ a := integral_nonneg_of_ae ((marks h).mono fun _ hy => sub_nonneg.mpr hy)
  have hg : 0 ≤ E.γ := measureReal_nonneg
  have hlin : s + s * stream E δ + (∑ i ∈ F, E.odds i) * (E.d-δ) / 2 ≤
      (1+a)*s*(∫ z in (0:ℝ)..1, E.generating F s z) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (integrated h hs F ho)
      (mul_nonneg (add_nonneg zero_le_one ha) hs.1.le))
    change s + s*(a+E.γ*(E.d-δ)/2) + _ ≤ _
    have hb := add_nonneg (mul_nonneg hs.1.le hg) hn
    linarith only [mul_nonneg (sub_nonneg.mpr hs') hb,
      mul_nonneg (mul_nonneg ha hs.1.le) hb]
  let f (i : ℕ) := E.odds i * (E.mean i-E.d)
  let g (i : ℕ) := f i * (∫ z in (0:ℝ)..1, E.generating ((F : Set ℕ) \ {i}) s z)
  have hl : ∑ i ∈ F, f i ≤ ∑ i ∈ F, g i := by
    refine Finset.sum_le_sum fun i hi => le_mul_of_one_le_right ?_ ?_
    · exact (First.coeff_bounds h.2.2.2.1 (ho hi).1 (d_pos h).le (labels h i (ho hi))).1
    · exact integral_one h hs (fun _ hj => ho hj.1)
  have he : E.B F s = (1+a)*s*(∫ z in (0:ℝ)..1, E.generating F s z) + ∑ i ∈ F, g i := by
    rw [Normal.B,tsum_fintype]
    exact congrArg ((1+a)*s*(∫ z in (0:ℝ)..1, E.generating F s z) + ·) (Finset.sum_coe_sort F g)
  rw [he]
  refine le_trans (le_of_eq ?_) (add_le_add hlin hl)
  unfold weight f
  rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_mul]
  ring

end Sharp.PS.Cutoff
