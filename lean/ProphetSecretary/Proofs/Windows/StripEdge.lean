module

public import ProphetSecretary.Proofs.Windows.Edge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two analytic edge inequalities in §1 of WINDOW_METHOD.md.
All estimates apply to the actual edge supremum, including when the set
of strictly positive choices is empty. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
namespace Sharp.Windows.Strip
open Profile

variable {g y b r z M : ℝ} {U Uc : Fn}

theorem gap_cont (hy : 0 ≤ y) (hi : IntegrableOn Uc (Icc 0 y)) :
    ContinuousOn (gap g y U Uc) (Icc 0 y) := by
  rw [← uIcc_of_le hy] at hi ⊢
  exact (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).sup
    ((intervalIntegral.continuousOn_primitive_interval_left hi).sub continuousOn_const)

/-- The reciprocal Jensen inequality, proved by integrating a square.
For positive D, the tangent bound used below is equivalent to
(q D - y)² / D ≥ 0. -/
private lemma reciprocal {D : Fn} {q : ℝ} (hy : 0 < y)
    (hc : ContinuousOn D (Icc 0 y)) (hd : ∀ t ∈ Icc 0 y, 0 < D t)
    (hq : (∫ t in (0:ℝ)..y, 1/D t) ≤ q) :
    0 < q ∧ y^2 ≤ q * ∫ t in (0:ℝ)..y, D t := by
  have hh : ContinuousOn (fun t => 1/D t) (Icc 0 y) :=
    continuousOn_const.div hc (fun t ht => (hd t ht).ne')
  have hp : 0 < q := lt_of_lt_of_le (intervalIntegral.integral_pos hy hh
    (fun t ht => (one_div_pos.mpr (hd t (Ioc_subset_Icc_self ht))).le)
    ⟨0,left_mem_Icc.mpr hy.le,one_div_pos.mpr (hd 0 (left_mem_Icc.mpr hy.le))⟩) hq
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) hy.le
  have hj := hh.intervalIntegrable_of_Icc (μ := volume) hy.le
  have hs : (∫ _ in (0:ℝ)..y, 2*q*y) ≤
      ∫ t in (0:ℝ)..y, q^2 * D t + y^2 * (1 / D t) := by
    refine intervalIntegral.integral_mono_on hy.le intervalIntegrable_const
      ((hi.const_mul _).add (hj.const_mul _)) ?_
    intro t ht
    rw [← mul_div_assoc, mul_one, ← sub_le_iff_le_add', le_div_iff₀ (hd t ht)]
    nlinarith only [sq_nonneg (q * D t - y)]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, intervalIntegral.integral_add
    (hi.const_mul _) (hj.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hs
  refine ⟨hp,le_of_mul_le_mul_left ?_ hp⟩
  linarith only [hs,mul_le_mul_of_nonneg_left hq (sq_nonneg y)]

/-- Linearize the exponential only after using the mean of the gap.
Here B is the actual rate, b any nonnegative lower bound. -/
private lemma live_linear {E : Fn} {B δ : ℝ} (hy : 0 < y) (hz : 0 ≤ z)
    (hb : 0 ≤ b) (hb' : b ≤ B) (hm : 0 ≤ M) (hc : ContinuousOn E (Icc 0 y))
    (havg : y * M ≤ ∫ t in (0:ℝ)..y, E t) (hδ : 0 < δ)
    (hd : ∀ t ∈ Icc 0 y, 0 < r * exp (-B*z*δ) - z*E t)
    (hi : (∫ t in (0:ℝ)..y, 1/(r * exp (-B*z*δ) - z*E t)) ≤ 1 - δ) :
    δ * (r + (b*y-M)*z) ≤ r-y-M*z := by
  obtain ⟨hq,hj⟩ := reciprocal (D := fun t => r * exp (-B*z*δ) - z*E t) hy
    (continuousOn_const.sub (continuousOn_const.mul hc)) hd hi
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((hc.intervalIntegrable_of_Icc hy.le).const_mul _),
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,
    intervalIntegral.integral_const_mul] at hj
  have ha : y + (1-δ)*z*M ≤ (1-δ)*r * exp (-(B*z*δ)) := by
    rw [← neg_mul,← neg_mul]
    apply le_of_mul_le_mul_left _ hy
    linarith only [hj,mul_le_mul_of_nonneg_left havg (mul_nonneg hq.le hz)]
  have he := mul_le_mul_of_nonneg_right ha (exp_pos (B*z*δ)).le
  rw [mul_assoc ((1-δ)*r), ← exp_add,neg_add_cancel,exp_zero,mul_one,add_mul] at he
  have hx : 1 + b*z*δ ≤ exp (B*z*δ) :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb' hz) hδ.le)).trans
      (by rw [add_comm]; exact add_one_le_exp _)
  have he1 := one_le_exp_iff.mpr (mul_nonneg (mul_nonneg (hb.trans hb') hz) hδ.le)
  linarith only [he,mul_le_mul_of_nonneg_left hx hy.le,
    mul_le_mul_of_nonneg_left he1 (mul_nonneg (mul_nonneg hq.le hz) hm)]

theorem edge_jensen (hy : 0 < y) (hz : 0 ≤ z) (hq : y ≤ r-z)
    (hb : 0 ≤ b) (hb' : b ≤ rate g y U) (hm : 0 ≤ M) (hm' : M ≤ b*y) (hm1 : M ≤ 1)
    (hc : ContinuousOn (gap g y U Uc) (Icc 0 y))
    (havg : y * M ≤ ∫ t in (0:ℝ)..y, gap g y U Uc t) :
    edge g y U Uc r z ≤ (r-y-M*z)/(r+(b*y-M)*z) := by
  have hr := hy.trans_le (hq.trans (sub_le_self r hz))
  have hd := add_pos_of_pos_of_nonneg hr (mul_nonneg (sub_nonneg.mpr hm') hz)
  change sSup (choices y (rate g y U) (gap g y U Uc) r z) ≤ _
  apply csSup_le (insert_nonempty _ _)
  rintro δ (rfl | ⟨hδ,hpos,hi⟩)
  · exact div_nonneg (by linarith only [hq,mul_le_of_le_one_left hz hm1]) hd.le
  · exact (le_div_iff₀ hd).mpr (live_linear hy hz hb hb' hm hc havg hδ hpos hi)

/-- No positive choice survives when the remaining mass is at most y. -/
theorem edge_zero (hy : 0 < y) (hz : 0 ≤ z) (hzr : z ≤ r) (hr : r ≤ y) (hg : 0 ≤ g)
    (hc : ContinuousOn (gap g y U Uc) (Icc 0 y)) : edge g y U Uc r z = 0 := by
  have havg : y * 0 ≤ ∫ t in (0:ℝ)..y, gap g y U Uc t := by
    rw [mul_zero]
    exact intervalIntegral.integral_nonneg hy.le
      (fun _ ht => le_max_of_le_left (mul_nonneg hg (sub_nonneg.mpr ht.2)))
  change sSup (choices y (rate g y U) (gap g y U Uc) r z) = 0
  apply IsGreatest.csSup_eq
  refine ⟨mem_insert _ _,?_⟩
  rintro δ (rfl | ⟨hδ,hpos,hi⟩)
  · exact le_rfl
  · have hh := live_linear hy hz (b := 0) le_rfl (hg.trans (le_max_left _ _))
      le_rfl hc havg hδ hpos hi
    simp only [zero_mul, sub_zero, add_zero] at hh
    have := mul_nonneg hδ.le (hz.trans hzr)
    rcases hr.eq_or_lt with he|he
    · exact (not_lt.mpr hh (by rw [he, sub_self]; exact mul_pos hδ hy)).elim
    · exact (not_lt.mpr this (hh.trans_lt (sub_neg.mpr he))).elim

/-- If a candidate price fails, a strictly positive choice already witnesses
the failure. Decreasing the rate and price preserves positive denominators,
so its transformed argument is valid for the reciprocal integral J. -/
theorem edge_live {P : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (hzr : z ≤ r)
    (hb : 0 ≤ b) (hb' : b ≤ rate g y U)
    (hc : ContinuousOn (gap g y U Uc) (Icc 0 y))
    (hP : 0 ≤ P) (ht : P < z * edge g y U Uc r z) :
    let x := z * exp (b*P) / r
    0 < x ∧ x ≤ exp (b*P) ∧ (∀ t ∈ Icc 0 y, 0 < 1-x*gap g y U Uc t) ∧
      P + J y (gap g y U Uc) x < x * (r*exp (-(b*P))) := by
  have hz' : 0 < z := hz.lt_of_ne (by
    rintro h
    rw [← h,zero_mul] at ht
    exact hP.not_gt ht)
  have hr := hz'.trans_le hzr
  let E := gap g y U Uc
  let B := rate g y U
  have hsup : P/z < sSup (choices y B E r z) :=
    (div_lt_iff₀ hz').mpr (by rw [mul_comm]; exact ht)
  obtain ⟨δ,hδ,he⟩ := exists_lt_of_lt_csSup (s := choices y B E r z)
    (insert_nonempty _ _) hsup
  have hv : P < z*δ := (div_lt_iff₀ hz').mp he |>.trans_eq (mul_comm δ z)
  rcases hδ with rfl | ⟨_,hd,hi⟩
  · rw [mul_zero] at hv
    exact (hP.not_gt hv).elim
  let x := z * exp (b*P) / r
  let Q := r * exp (-(b*P))
  have hQ : 0 < Q := mul_pos hr (exp_pos _)
  have hx : 0 < x := div_pos (mul_pos hz' (exp_pos _)) hr
  have heq : x*Q = z := by
    unfold x Q
    rw [← mul_assoc, div_mul_cancel₀ _ hr.ne', mul_assoc, ← exp_add,
      add_neg_cancel, exp_zero, mul_one]
  have hweak : r * exp (-B*z*δ) ≤ Q := by
    apply mul_le_mul_of_nonneg_left _ hr.le
    rw [exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff,mul_assoc]
    exact mul_le_mul hb' hv.le hP (hb.trans hb')
  let D := fun t => r * exp (-B*z*δ) - z*E t
  have hD (t) (ht : t ∈ Icc 0 y) : 0 < Q-z*E t :=
    (hd t ht).trans_le (sub_le_sub hweak le_rfl)
  have hden (t) (ht : t ∈ Icc 0 y) : 0 < 1-x*E t := by
    apply pos_of_mul_pos_left _ hQ.le
    rw [sub_mul,one_mul,mul_right_comm,heq]
    exact hD t ht
  have hj : IntervalIntegrable (fun t => x / (1-x*E t)) volume 0 y := by
    apply ContinuousOn.intervalIntegrable_of_Icc hy
    exact continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul hc))
      (fun _ h => (hden _ h).ne')
  have hk : IntervalIntegrable (fun t => 1 / D t) volume 0 y := by
    apply ContinuousOn.intervalIntegrable_of_Icc hy
    exact continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul hc))
      (fun _ h => (hd _ h).ne')
  have hjle : J y E x ≤ z * (1-δ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hi hz)
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hy hj (hk.const_mul z) ?_
    intro t h
    rw [mul_one_div]
    refine le_trans (b := z / (Q-z*E t)) ?_
      (div_le_div_of_nonneg_left hz (hd t h) (sub_le_sub hweak le_rfl))
    rw [div_le_div_iff₀ (hden t h) (hD t h),mul_sub,heq,mul_sub,mul_one]
    exact le_of_eq (by ring)
  refine ⟨hx, (div_le_iff₀ hr).mpr ((mul_le_mul_of_nonneg_right hzr
    (exp_pos _).le).trans_eq (mul_comm _ _)),hden,?_⟩
  change P + J y E x < x * Q
  rw [heq]
  linarith only [hv,hjle]

end Sharp.Windows.Strip
