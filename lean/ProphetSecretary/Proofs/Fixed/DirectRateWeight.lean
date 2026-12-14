module

public import ProphetSecretary.Proofs.Fixed.DirectRateProduct
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.DirectCheck
open Loss Rank
namespace Parameter
variable {p q d k x : ℝ} {S : Set ℝ} {W : Fn}

/-- Secant form of the second derivative estimate 1+2·(1/2)+1/3. -/
theorem weighted (h : Smooth S W) (hs : ∀ t ∈ S, 0 ≤ t) (hd : d ∈ unit)
    (hk : k ∈ unit) (hx : 0 ≤ x) (hb : ∀ t ∈ S, W t ≤ 1) :
    Upper (7/3*k) S (fun t => exp (-t*d)*k*(W t-x)) := by
  have hc := h.curv.1
  refine (upper_iff hc).mpr ?_
  intro p hp q hq hpq α β hα hβ he
  let r := α*p+β*q
  have hr : r ∈ S := hc hp hq hα hβ he
  let D := α*β*(q-p)^2/2
  have hD : 0 ≤ D := by unfold D; positivity
  let P := exp (-p*d)
  let Q := exp (-q*d)
  let R := exp (-r*d)
  have he' (t : ℝ) (ht : t ∈ S) : exp (-t*d) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hs _ ht)) hd.1)
  have hpq' : α*P+β*Q ∈ unit := convex_Icc (0:ℝ) 1
    ⟨(exp_pos _).le,he' _ hp⟩ ⟨(exp_pos _).le,he' _ hq⟩ hα hβ he
  have hj : 0 ≤ α*P+β*Q-R := by
    have hh := convexOn_exp.2 (mem_univ (-p*d)) (mem_univ (-q*d)) hα hβ he
    simp only [smul_eq_mul] at hh
    rw [show α*(-p*d)+β*(-q*d) = -r*d by unfold r; ring] at hh
    exact sub_nonneg.mpr hh
  have ht : α*P+β*Q-R ≤ D :=
    ((upper_iff hc).mp (exp_upper hc hs hd.1) p hp q hq hpq α β hα hβ he).trans
      (mul_le_of_le_one_left hD (pow_le_one₀ hd.1 hd.2))
  have hs₁ : (α*P+β*Q-R)*(W r-x) ≤ D :=
    (mul_le_of_le_one_right hj ((sub_le_self _ hx).trans (hb _ hr))).trans ht
  have hs₂ : (α*P+β*Q)*(α*W p+β*W q-W r) ≤ 1/3*D :=
    (mul_le_mul_of_nonneg_left ((upper_iff hc).mp h.curv p hp q hq hpq α β hα hβ he)
      hpq'.1).trans (mul_le_of_le_one_left (by positivity) hpq'.2)
  have hs₃ : α*β*((P-Q)*(W p-W q)) ≤ D := by
    have hw := h.slope p hp q hq hpq
    have hu : P-Q ≤ q-p := (exp_diff (hs _ hp) hpq hd.1).trans
      (mul_le_of_le_one_left (sub_nonneg.mpr hpq) hd.2)
    have hh := mul_le_mul hu hw.2 (sub_nonneg.mpr hw.1) (sub_nonneg.mpr hpq)
    exact (mul_le_mul_of_nonneg_left hh (mul_nonneg hα hβ)).trans_eq (by unfold D; ring)
  have hh : α*(P*(W p-x))+β*(Q*(W q-x))-R*(W r-x) ≤ 7/3*D := by
    linarith only [hs₁,hs₂,hs₃,congrArg (· * (α*P*W p + β*Q*W q)) he]
  have hh' := mul_le_mul_of_nonneg_left hh hk.1
  unfold P Q R r D at hh'
  linarith only [hh']

end Parameter
end Sharp.Fixed.DirectCheck
