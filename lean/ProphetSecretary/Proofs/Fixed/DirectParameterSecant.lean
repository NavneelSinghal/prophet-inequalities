module

public import ProphetSecretary.Proofs.Fixed.DirectParameter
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

variable {α β p q M K A B C P Q R ε : ℝ} {S : Set ℝ} {f g : Fn}

theorem secant_id (he : α + β = 1) (p q : ℝ) :
    α*p^2 + β*q^2 - (α*p+β*q)^2 = α*β*(q-p)^2 := by
  linarith only [congrArg (· * (α*p^2+β*q^2)) he]

theorem upper_iff (hs : Convex ℝ S) : Upper M S f ↔
    ∀ p ∈ S, ∀ q ∈ S, p ≤ q → ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α+β=1 →
      α*f p + β*f q - f (α*p+β*q) ≤ M*(α*β*(q-p)^2/2) := by
  constructor
  · intro h p hp q hq _ α β hα hβ he
    have hu := h.2 hp hq hα hβ he
    simp only [smul_eq_mul] at hu
    linarith only [hu,congrArg (M * ·) (secant_id he p q)]
  intro h
  refine ⟨hs,?_⟩
  intro p hp q hq α β hα hβ he
  simp only [smul_eq_mul]
  rcases le_total p q with hpq|hqp
  · linarith only [h p hp q hq hpq α β hα hβ he,congrArg (M * ·) (secant_id he p q)]
  have hw := h q hq p hp hqp β α hβ hα ((add_comm _ _).trans he)
  rw [add_comm (β*q)] at hw
  linarith only [hw,congrArg (M * ·) (secant_id he p q)]

/-- A crossing can affect the secant estimate only when the two endpoint
prices lie on opposite sides of the mark. The two linear bounds describe
the error on either side of the intermediate crossing. -/
theorem crossing_error (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (ha : A ∈ unit) (hb : B ∈ unit) (hc : 0 ≤ C)
    (hPQ : Q ≤ P) (hε : P-Q ≤ ε) (hM : 0 ≤ M)
    (hu : α*(A*P)+β*(B*Q)-C*R ≤ M) :
    α*(A*pos P)+β*(B*pos Q)-C*pos R-M ≤ min (α*pos P) (β*pos (ε-P)) := by
  have hn := le_min (mul_nonneg hα (show 0 ≤ pos P from le_max_right _ _))
    (mul_nonneg hβ (show 0 ≤ pos (ε-P) from le_max_right _ _))
  have hr : C*R ≤ C*pos R := mul_le_mul_of_nonneg_left (le_max_left _ _) hc
  have hr' : 0 ≤ C*pos R := mul_nonneg hc (le_max_right _ _)
  rcases le_total 0 Q with hq|hq
  · rw [show pos Q = Q from max_eq_left hq,
      show pos P = P from max_eq_left (hq.trans hPQ)]
    rw [show pos P = P from max_eq_left (hq.trans hPQ)] at hn
    linarith only [hu,hr,hn]
  rw [show pos Q = 0 from max_eq_right hq,mul_zero,mul_zero,add_zero]
  rcases le_total P 0 with hp|hp
  · refine le_trans ?_ hn
    rw [show pos P = 0 from max_eq_right hp,mul_zero,mul_zero]
    linarith only [hr',hM]
  refine le_min ?_ ?_
  · have hh := mul_le_of_le_one_left (show 0 ≤ pos P from le_max_right _ _) ha.2
    linarith only [hr',hM,mul_le_mul_of_nonneg_left hh hα]
  · have hh : -(B*Q) ≤ pos (ε-P) := by
      refine le_trans ?_ (le_max_left _ _)
      linarith only [hε,mul_le_mul_of_nonpos_right hb.2 hq]
    rw [show pos P = P from max_eq_left hp]
    linarith only [hu,hr,mul_le_mul_of_nonneg_left hh hβ]

theorem upper_add (hf : Upper M S f) (hg : Upper K S g) :
    Upper (M+K) S (fun t => f t + g t) := by
  refine (upper_iff hf.1).mpr ?_
  intro p hp q hq hpq α β hα hβ he
  linarith only [(upper_iff hf.1).mp hf p hp q hq hpq α β hα hβ he,
    (upper_iff hg.1).mp hg p hp q hq hpq α β hα hβ he]

theorem upper_mono (hf : Upper M S f) (hm : M ≤ K) : Upper K S f := by
  refine (upper_iff hf.1).mpr ?_
  intro p hp q hq hpq α β hα hβ he
  exact ((upper_iff hf.1).mp hf p hp q hq hpq α β hα hβ he).trans
    (mul_le_mul_of_nonneg_right hm (by positivity))

/-- Multiplication by the outer rate. Any nonincreasing part of the fee
can be omitted when bounding the extra term in the product rule. -/
theorem upper_mul_rate (hf : Upper M S f) (hM : 0 ≤ M)
    (hs : S ⊆ Icc (0:ℝ) A)
    (hk : ∀ p ∈ S, ∀ q ∈ S, p ≤ q → f q - f p ≤ K*(q-p)) :
    Upper (A*M+2*K) S (fun t => t*f t) := by
  refine (upper_iff hf.1).mpr ?_
  intro p hp q hq hpq α β hα hβ he
  have hw := hs (hf.1 hp hq hα hβ he)
  simp only [smul_eq_mul] at hw
  have hu := (upper_iff hf.1).mp hf p hp q hq hpq α β hα hβ he
  have hi := mul_le_mul_of_nonneg_left hu hw.1
  have hj := mul_le_mul_of_nonneg_right hw.2
    (show 0 ≤ M*(α*β*(q-p)^2/2) by positivity)
  have hl := mul_le_mul_of_nonneg_left (hk p hp q hq hpq)
    (mul_nonneg (mul_nonneg hα hβ) (sub_nonneg.mpr hpq))
  linarith only [hi,hj,hl,congrArg (· * (α*p*f p + β*q*f q)) he]

end Parameter
end Sharp.Fixed.DirectCheck
