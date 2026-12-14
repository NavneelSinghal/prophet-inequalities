module

public import ProphetSecretary.Proofs.Prices.DensityLabel
public import ProphetSecretary.Proofs.Prices.DensityIntegrability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare the two crossing products to each other, and bound the first
from below by one minus the total residual displacement. -/

@[expose] public section
noncomputable section
open Real Set
namespace Sharp.Prices.Density

variable {G : Game} {u : Data} {x s l : ℝ} {δ : ℕ → ℝ}

def rate (G : Game) (i : ℕ) := -log (1-success G i)
def residual (G : Game) (δ : ℕ → ℝ) (s : ℝ) (i : ℕ) :=
  pos (δ i - success G i/(1-success G i)*s)

private theorem prod_lower {ι : Type} (S : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    1 - (∑ i ∈ S, pos (1-f i)) ≤ ∏ i ∈ S, f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    have hz : 0 ≤ ∑ j ∈ S, pos (1-f j) := Finset.sum_nonneg fun _ _ => le_max_right _ _
    by_cases h : 1 ≤ ∑ j ∈ S, pos (1-f j)
    · exact (sub_nonpos.mpr (h.trans (le_add_of_nonneg_left (le_max_right _ _)))).trans
        (mul_nonneg (hf i) (Finset.prod_nonneg fun j _ => hf j))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (hf i))
    have h1 : 1-f i ≤ pos (1-f i) := le_max_left _ _
    have h0 : 0 ≤ pos (1-f i) := le_max_right _ _
    linarith only [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr (le_of_not_ge h)),mul_nonneg h0 hz]

private theorem ratio (hp : ∀ i ∈ G.active, success G i < 1)
    (hd : displacement G x δ) (hs : s ∈ Icc 0 1) (i : G.active) :
    (1-δ i)*exp (rate G i*s) ≤ 1-δ i+success G i/(1-success G i)*s := by
  have he := convexOn_exp.2 (mem_univ (rate G i)) (mem_univ (0:ℝ))
    hs.1 (sub_nonneg.mpr hs.2) (add_sub_cancel ..)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,exp_zero,
    mul_comm s (rate G i)] at he
  have ho : success G i/(1-success G i) = exp (rate G i)-1 := odds_eq (hp i i.property) rfl
  have hnn : 0 ≤ success G i/(1-success G i) :=
    div_nonneg MeasureTheory.measureReal_nonneg (sub_pos.mpr (hp i i.property)).le
  have hi := (hd i i.property).1
  have hf : exp (rate G i*s) ≤ 1+success G i/(1-success G i)*s := by
    rw [ho]
    linarith only [he]
  refine (mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hi.2)).trans ?_
  linarith only [mul_nonneg hi.1 (mul_nonneg hnn hs.1)]

theorem density_product [Fintype G.active] (hu : 0 ≤ u.l)
    (hp : ∀ i ∈ G.active, success G i < 1) (hd : displacement G x δ)
    (hs : s ∈ Icc 0 1) (hl : (∑ i : G.active, rate G i) = u.l)
    (hr : (∑ i : G.active, residual G δ s i) ≤ u.denLoss x s) :
    u.q * pos (1-u.denLoss x s) * (1+u.φ x s*(1-exp (-u.l*s))/2) ≤
      u.q*((1+u.φ x s/2)*crossing G δ s - u.φ x s/2*crossing G δ 0) := by
  let f (i : G.active) := 1-δ i+success G i/(1-success G i)*s
  have hd' (i : G.active) := (hd i i.property).1
  have hf (i : G.active) : 0 ≤ f i :=
    add_nonneg (sub_nonneg.mpr (hd' i).2) (mul_nonneg
      (div_nonneg MeasureTheory.measureReal_nonneg (sub_pos.mpr (hp i i.property)).le) hs.1)
  have he : crossing G δ s = ∏ i, f i := tprod_fintype _
  have ha : pos (1-u.denLoss x s) ≤ crossing G δ s := by
    rw [he]
    have hr' (i : G.active) : residual G δ s i = pos (1-f i) := by
      unfold residual f
      congr 1
      ring
    simp_rw [hr'] at hr
    exact max_le ((sub_le_sub_left hr _).trans (prod_lower _ f hf))
      (Finset.prod_nonneg fun i _ => hf i)
  have hb : crossing G δ 0 ≤ crossing G δ s * exp (-u.l*s) := by
    rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),he,
      crossing,tprod_fintype,← hl,Finset.sum_mul,Real.exp_sum,← Finset.prod_mul_distrib]
    simp only [mul_zero,add_zero]
    exact Finset.prod_le_prod₀ (fun i _ =>
      mul_nonneg (sub_nonneg.mpr (hd' i).2) (exp_pos _).le) (fun i _ => ratio hp hd hs i)
  have hφ := (phi_mem u hs.1 x).1
  have hc : 0 ≤ 1+u.φ x s*(1-exp (-u.l*s))/2 :=
    add_nonneg zero_le_one (div_nonneg (mul_nonneg hφ (sub_nonneg.mpr (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) hs.1)))) zero_le_two)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right ha hc).trans ?_) u.q_pos.le
  linarith only [mul_le_mul_of_nonneg_left hb hφ]

end Sharp.Prices.Density
