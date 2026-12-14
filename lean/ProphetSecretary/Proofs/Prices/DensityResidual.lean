module

public import ProphetSecretary.Proofs.Prices.DensityProduct
public import ProphetSecretary.Proofs.Prices.CrossingsData
public import ProphetSecretary.Proofs.Prices.Movement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the movement estimate as the displacement of each label, capped
at one. Summing the single-label inequalities gives the loss term in
ran.tex:642–660. -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped Classical
namespace Sharp.Prices.Density

variable {G : Game} {u : Data} {x s : ℝ} {N : ℕ → ℝ}

def excess (u : Data) (G : Game) (i : ℕ) :=
  Movement.mean G i - success G i * u.a

def raw (u : Data) (G : Game) (x : ℝ) (i : ℕ) :=
  let p := success G i
  if x ≤ u.a then (excess u G i + p*(u.a-x/2))/(1-p/2)
  else (excess u G i + p*(u.a/2))/((1-p/2)*T₀ (u.l-rate G i))

def shift (u : Data) (G : Game) (x : ℝ) (i : ℕ) := min 1 (raw u G x i)

private theorem cut_mem (h : Crossings.Setup G) {S : Set ℕ} (hS : S ⊆ G.active) (x : ℝ) :
    cut G S x ∈ Icc 0 1 := by
  have hf := h.finite.subset hS
  have hh := (Crossings.facts h (hf.coe_toFinset.subset.trans hS) x).1
  rwa [hf.coe_toFinset] at hh

theorem shift_valid (h : Crossings.Setup G) (ha : 0 < u.a)
    (hl : (∑' i : G.active, rate G i) = u.l)
    (hs : ∀ i ∈ G.active, ∀ᵐ y ∂G.law i, y = 0 ∨ u.a ≤ y)
    (hv : ∀ i ∈ G.active, 0 ≤ excess u G i) (hx : 0 < x) :
    displacement G x (shift u G x) := by
  intro i hi
  have hp : 0 ≤ success G i := measureReal_nonneg
  have hd : 0 < 1-success G i/2 := by linarith only [h.success_lt i hi]
  refine ⟨⟨le_min zero_le_one ?_,min_le_left _ _⟩,?_⟩
  · have hh := hv i hi
    have ht := Movement.T₀_pos (u.l-rate G i)
    unfold raw
    dsimp only
    split
    · exact div_nonneg (add_nonneg hh (mul_nonneg hp (by linarith))) hd.le
    · positivity
  intro S hS hn
  refine le_min ?_ ?_
  · have he := (cut_mem h (insert_subset hi hS) x).1
    exact (sub_le_self _ he).trans (cut_mem h hS x).2
  obtain ⟨B,hB⟩ := h.unit.1.1
  have hm := Movement.mean_eq (hB.2.2.1 i hi).1
  have hh := movement_verified G h.unit h.finite h.zero u.a ha
    (fun j hj => ⟨h.success_lt j hj,hs j hj⟩) S hS i hi hn x hx
  change (∑' j : G.active, -log (1-success G j)) = u.l at hl
  unfold Movement.mean at hm
  dsimp only at hh
  rw [hl] at hh
  refine hh.trans_eq ?_
  unfold raw excess Movement.mean rate
  dsimp only
  rw [sub_neg_eq_add]
  conv_rhs => rw [hm]
  split
  · ring
  · rw [div_mul_eq_div_div]
    ring

private theorem sum_min {ι : Type} [Fintype ι] {k n : ι → ℝ}
    (hk : ∀ i, 0 ≤ k i) (hn : ∀ i, 0 ≤ n i) {c : ℝ} (hc : 0 ≤ c) :
    (∑ i, min (k i*n i/2) (k i^2/2*c)) ≤
      min ((∑ i, k i)*(∑ i, n i)/2) ((∑ i, k i)^2/2*c) := by
  apply le_min
  · rw [Finset.mul_sum,Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => (min_le_left _ _).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => hk j) (Finset.mem_univ i)) (hn i)) zero_le_two
  · refine (Finset.sum_le_sum (fun i _ => min_le_right (k i*n i/2) (k i^2/2*c))).trans ?_
    rw [← Finset.sum_mul,← Finset.sum_div]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => hk i)) zero_le_two) hc

theorem residual_sum [Fintype G.active] (h : Crossings.Setup G)
    (ha : 0 ≤ u.a) (hV : u.a ≤ u.V) (hs : 0 ≤ s)
    (hl : (∑ i : G.active, rate G i) = u.l)
    (hn : (∑ i : G.active, N i) = u.K - u.l*u.a)
    (hv : ∀ i ∈ G.active, let v := excess u G i
                          0 ≤ v ∧ v ≤ N i ∧ v^2 ≤ 2*(u.V-u.a)*(N i-v)) :
    (∑ i : G.active, residual G (shift u G x) s i) ≤ u.denLoss x s := by
  have hp (i : G.active) : success G i ∈ Ico 0 1 :=
    ⟨measureReal_nonneg,h.success_lt i i.property⟩
  have hk (i : G.active) : 0 ≤ rate G i :=
    neg_nonneg.mpr (log_nonpos (sub_pos.mpr (hp i).2).le (sub_le_self _ (hp i).1))
  have hN (i : G.active) : 0 ≤ N i := (hv i i.property).1.trans (hv i i.property).2.1
  by_cases hx : x ≤ u.a
  · have he (i : G.active) := residual_low (k := rate G i) (δ := shift u G x i) (hp i) rfl (hk i) ha hV hx hs
      (hv i i.property).1 (hv i i.property).2.1 (hv i i.property).2.2
      (by simp only [shift,raw,ite_eq_left hx]; exact min_le_right _ _)
    refine (Finset.sum_le_sum (fun i _ => he i)).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,hl,hn]
    have hb := sum_min hk hN (c := pos ((u.V-u.a)/4-s)) (le_max_right _ _)
    rw [hl,hn] at hb
    simp only [Data.denLoss,ite_eq_left hx]
    exact add_le_add le_rfl hb
  · have hu (i : G.active) : rate G i ≤ u.l := by
      rw [← hl]
      exact Finset.single_le_sum (fun j _ => hk j) (Finset.mem_univ i)
    have he (i : G.active) := residual_high (k := rate G i) (δ := shift u G x i) (hp i) rfl (hk i) (hu i) ha hs
      (hv i i.property).1 (hv i i.property).2.1
      (by simp only [shift,raw,ite_eq_right hx]; exact min_le_right _ _)
    refine (Finset.sum_le_sum (fun i _ => he i)).trans ?_
    rw [← Finset.sum_div,Finset.sum_add_distrib,← Finset.sum_mul,hl,hn]
    simp only [Data.denLoss,ite_eq_right hx,denom,le_refl]

end Sharp.Prices.Density
