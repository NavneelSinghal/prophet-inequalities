module

public import ProphetSecretary.Proofs.IID.UpperPrize
public import ProphetSecretary.Proofs.IID.UpperODE
public import ProphetSecretary.Proofs.IID.PoissonReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Real Set

namespace Sharp.IID.Upper

/-- Since exp(1/J) ≥ 1 + 1/J, the expected payout of the added prize alone
is at least the probability of seeing no such prize. -/
private lemma prize_payout {J : ℝ} (hJ : 0 < J) :
    exp (-(1/J)) ≤ J * (1 - exp (-(1/J))) := by
  have h : (1/J + 1) * exp (-(1/J)) ≤ 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    exact add_one_le_exp _
  rw [add_mul, one_mul, one_div, inv_mul_eq_div] at h
  rw [mul_comm J, ← div_le_iff₀ hJ, one_div]
  exact le_sub_iff_add_le.mpr h

/-- The gap at the limiting policy determines a finite prize large enough
to give a strict upper bound. Only the two tangent bounds for exp are used. -/
theorem cp_lt_of_limit {I : Ranked} {v w : ℝ → ℝ}
    (hb : ∃ A, ∀ z ∈ Ioo (0:ℝ) I.rate, I.x z ≤ A)
    (hl : limiting I v w) (hg : w 1 < upper*(1+I.game.P))
    (he : ∀ K : Ranked, K.equations K.V K.W ∧ K.game.V = K.U 1) : CP < upper := by
  obtain ⟨A,hA⟩ := hb
  let B := upper * (1 + I.game.P)
  have hgap : 0 < B - w 1 := sub_pos.mpr hg
  obtain ⟨J,hJ⟩ := exists_gt (max (max I.d A) (B / (B - w 1)))
  obtain ⟨hmax,hsize⟩ := max_lt_iff.mp hJ
  obtain ⟨hd,hbound⟩ := max_lt_iff.mp hmax
  have hpos := I.hd.trans_lt hd
  have hupper : 0 < upper := by norm_num [upper]
  have hB : 0 ≤ B := mul_nonneg hupper.le (add_nonneg zero_le_one I.prophet_pos.le)
  have hcost : B / J < B - w 1 := by
    rw [div_lt_iff₀ hpos, mul_comm]
    exact (div_lt_iff₀ hgap).mp hsize
  have hw : w 1 < B * exp (-(1/J)) := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hB)
    rw [mul_add, mul_one, mul_neg, ← mul_div_assoc, mul_one]
    linarith only [hcost]
  have hmark : ∀ z ∈ Ioo (0:ℝ) I.rate, I.x z ≤ J := fun z hz =>
    (hA z hz).trans hbound.le
  let K := prize I J hmark hd
  have hV : K.game.V ≤ w 1 := by
    rw [(he K).2]
    simpa only [Ranked.W, one_mul] using
      limiting_comparison (K := K) hl rfl (prize_gain I J hmark hd) (he K).1
  have hP : B * exp (-(1/J)) ≤ upper * K.game.P := by
    rw [show K.game.P = _ from prize_prophet I J hmark hd, show B = upper * (1 + I.game.P) from rfl,
      mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hupper.le
    rw [add_mul, one_mul, mul_comm I.game.P]
    exact add_le_add (prize_payout hpos) le_rfl
  rw [reduce_inf_poisson]
  refine lt_of_le_of_lt (b := K.ratio) ?_ ((div_lt_iff₀ K.prophet_pos).mpr
    (lt_of_le_of_lt hV (hw.trans_le hP)))
  refine csInf_le ⟨0, ?_⟩ ⟨K, mem_univ _, rfl⟩
  rintro _ ⟨L, _, rfl⟩
  exact L.ratio_nonneg

end Sharp.IID.Upper
