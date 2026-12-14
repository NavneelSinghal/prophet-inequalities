module

public import ProphetSecretary.Proofs.Prices.MovementWeight
public import ProphetSecretary.Proofs.Prices.MovementCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Movement of the crossing time, ran.tex:541–640. The comparisons are
made just inside the interval between cutoffs. The interval length then
obeys the same estimate, even when either cutoff is an endpoint. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal Classical
namespace Sharp.Prices

namespace Movement
open PS PS.Flow Game

variable {G : Game} {i : ℕ} {S : Finset ℕ} {s t x a : ℝ}

private theorem lower_gap (h : G.finiteUnit) (hν : G.ν = 0) (ha : 0 < a)
    (hl : ∀ j ∈ G.active, success G j < 1 ∧ ∀ᵐ y ∂G.law j, y = 0 ∨ a ≤ y)
    (hS : (S : Set ℕ) ⊆ G.active) (hi : i ∈ G.active) (hnS : i ∉ S)
    (hx : x ≤ a) (hs : s ∈ Ioc (0:ℝ) 1) (ht : t ∈ Ioc s 1)
    (hv : x ≤ G.v (insert i (S : Set ℕ)) s) (hu : G.v S t < x) :
    t-s ≤ (mean G i-success G i*x/2)/(1-success G i/2) := by
  let T := duration G S
  let δ := x-firstValue G S s
  have hp : 0 ≤ success G i := measureReal_nonneg
  have hp' := (hl i hi).1
  have hd : 0 < 1-success G i/2 := by linarith
  have hl' : ∀ j ∈ G.active, success G j < 1 := fun j hj => (hl j hj).1
  have hT : T ∈ Ioc 0 1 := duration_mem hl' hS
  have hv' : x ≤ firstValue G (insert i S) s := by
    refine firstValue_ge h hν ha hl (insert_sub hi hS) hs hx ?_
    rwa [continuation,Finset.coe_insert]
  have hu' : firstValue G S t ≤ x :=
    (firstValue_le h hν hl' hS (show t ∈ Ioc (0:ℝ) 1 from ⟨hs.1.trans ht.1,ht.2⟩)).trans hu.le
  have hδ : T*(t-s) ≤ δ := by
    have he : firstValue G S t - firstValue G S s = T*(t-s) := by
      unfold firstValue T
      ring
    unfold δ
    linarith only [hu',he]
  have hδ' := (mul_nonneg hT.1.le (sub_nonneg.mpr ht.1.le)).trans hδ
  have hh : δ ≤ T*(mean G i-success G i*firstValue G S s/2) :=
    (sub_le_sub_right hv' _).trans (firstValue_insert h hl' hS hnS hs.1.le)
  rw [le_div_iff₀ hd]
  apply le_of_mul_le_mul_left _ hT.1
  have hb := mul_le_of_le_one_left (mul_nonneg hp hδ') hT.2
  have hc := mul_le_mul_of_nonneg_right hδ hd.le
  unfold δ at hh hb hc
  linarith only [hh,hb,hc]

private theorem upper_gap (h : G.finiteUnit) (hν : G.ν = 0) (ha : 0 < a)
    (hl : ∀ j ∈ G.active, success G j < 1 ∧ ∀ᵐ y ∂G.law j, y = 0 ∨ a ≤ y)
    (hS : (S : Set ℕ) ⊆ G.active) (hi : i ∈ G.active) (hnS : i ∉ S)
    (hx : a < x) {T : ℝ} (hT : 0 < T) (hT' : T ≤ duration G S)
    (hs : s ∈ Ioc (0:ℝ) 1) (ht : t ∈ Ioc s 1)
    (hv : x ≤ G.v (insert i (S : Set ℕ)) s) (hu : G.v S t < x) :
    t-s ≤ (mean G i-success G i*a/2)/(1-success G i/2)/T := by
  obtain ⟨B,hB⟩ := h.1.1
  have hr : regular G B := ⟨hB,h.1.2.1,h.2.1.symm ▸ zero_lt_one,by simp [positiveMarks,hν]⟩
  have hp : 0 ≤ success G i := measureReal_nonneg
  have hp' := (hl i hi).1
  have hd : 0 < 1-success G i/2 := by linarith
  have hh := marginal_gain hr hν h.2.1 hi (hl i hi).2 ha hS hnS hs
  rw [continuation,continuation,Finset.coe_insert] at hh
  have hδ : (t-s)*T ≤ x-G.v S s := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hT' (sub_nonneg.mpr ht.1.le)).trans
      ((slope h hν hS hs ht).trans (sub_le_sub_right hu.le _))
  have hmin : a-(x-G.v S s) ≤ min a (G.v S s) := by
    apply le_min
    · exact sub_le_self _ ((mul_nonneg (sub_nonneg.mpr ht.1.le) hT.le).trans hδ)
    · linarith only [hx]
  rw [le_div_iff₀ hT,le_div_iff₀ hd]
  exact (mul_le_mul_of_nonneg_right hδ hd.le).trans
    (by linarith only [hh,hv,mul_le_mul_of_nonneg_left hmin hp])

end Movement
open Movement

/-- ps/ran.tex:541 · lemma ran:movement -/
theorem movement_verified (G : Game) (h : G.finiteUnit) (hfin : G.active.Finite) (hν : G.ν = 0)
    (a : ℝ) (ha : 0 < a) (hl : ∀ j ∈ G.active, success G j < 1 ∧
      ∀ᵐ y ∂G.law j, y = 0 ∨ a ≤ y)
    (S : Set ℕ) (hS : S ⊆ G.active) (i : ℕ) (hi : i ∈ G.active) (hnS : i ∉ S)
    (x : ℝ) (hx : 0 < x) :
    let l := ∑' j : G.active, -log (1-success G j)
    let p := success G i
    let m := (∫ y, y ∂G.law i)/p
    cut G S x - cut G (insert i S) x ≤ p/(1-p/2) *
      (if x ≤ a then m-x/2 else (m-a/2)/T₀ (l+log (1-p))) := by
  intro l p m
  let R := (hfin.subset hS).toFinset
  have he : (R : Set ℕ) = S := (hfin.subset hS).coe_toFinset
  have hR : (R : Set ℕ) ⊆ G.active := he.subset.trans hS
  have hnR : i ∉ R := fun h' => hnS (he.subset h')
  have hl' : ∀ j ∈ G.active, success G j < 1 := fun j hj => (hl j hj).1
  have hp : 0 ≤ p := measureReal_nonneg
  have hd : 0 < 1-p/2 := by have : p < 1 := (hl i hi).1; linarith
  obtain ⟨B,hB⟩ := h.1.1
  have ho := (hB.2.2.1 i hi).1
  have hm : mean G i = p*m := mean_eq ho
  have hmean := mean_ge ho (hl i hi).2 ha
  have hmu (y : ℝ) (hy₀ : 0 < y) (hy : y ≤ a) : 0 ≤ mean G i - success G i*y/2 := by
    have hp' : 0 ≤ success G i := hp
    linarith only [hmean,mul_le_mul_of_nonneg_left hy hp',mul_nonneg hp' hy₀.le]
  have hform (y : ℝ) :
      p/(1-p/2)*(m-y/2) = (mean G i-success G i*y/2)/(1-success G i/2) := by
    rw [hm]
    change p/(1-p/2)*(m-y/2) = (p*m-p*y/2)/(1-p/2)
    ring
  rw [← he,← Finset.coe_insert]
  by_cases hxa : x ≤ a
  · rw [ite_eq_left hxa,hform]
    refine cut_gap h hν hl' hR (insert_sub hi hR) (div_nonneg (hmu x hx hxa) hd.le) ?_
    intro s hs t ht hv hu
    rw [Finset.coe_insert] at hv
    exact lower_gap h hν ha hl hR hi hnR hxa hs ht hv hu
  · have hT := T₀_pos (l+log (1-p))
    rw [ite_eq_right hxa,← mul_div_assoc,hform]
    refine cut_gap h hν hl' hR (insert_sub hi hR)
      (div_nonneg (div_nonneg (hmu a ha le_rfl) hd.le) hT.le) ?_
    intro s hs t ht hv hu
    rw [Finset.coe_insert] at hv
    exact upper_gap h hν ha hl hR hi hnR (not_le.mp hxa) hT
      (T₀_le_duration hfin hl' hR hi hnR) hs ht hv hu

end Sharp.Prices
