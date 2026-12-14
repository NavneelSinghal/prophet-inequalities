module

public import ProphetSecretary.Proofs.IID.CellLaw
public import ProphetSecretary.Proofs.IID.LPList
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal

namespace Sharp.IID.Cell
open Sharp.IID.Finite
open scoped Ranked

variable (I : Ranked)

theorem game_tail (z : ℝ) :
    exceed I.game.sample I.game.M z = if z < I.d then 1 else 1 - exp (-I.ν.real (Ioi z)) := by
  have he : {w | z < I.game.M w} = (I.game.M ⁻¹' Iic z)ᶜ := by
    ext w
    simp
  rw [exceed,he,probReal_compl_eq_one_sub (I.game.measurable_M measurableSet_Iic),
    Measure.real,← Measure.map_apply I.game.measurable_M measurableSet_Iic,Ranked.game,
    Restricted.M_cdf _ _ _ I.hd]
  split_ifs
  · simp
  · rw [ENNReal.toReal_ofReal (exp_pos _).le]

theorem chord (n : ℕ) {w a : ℝ} (hw : 0 ≤ w) (hn : (n:ℝ)*w ≤ 1) (ha : w*a ≤ 1) :
    (n:ℝ)*w*(1-exp (-a)) ≤ 1 - (1 - w*a)^n := by
  have he : (1 - w*a)^n ≤ exp ((n:ℝ)*w*(-a)) := by
    rw [mul_assoc, mul_neg, exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr ha) (by linarith [add_one_le_exp (-(w*a))]) n
  have hc := convexOn_exp.2 (mem_univ (-a)) (mem_univ 0)
    (mul_nonneg (Nat.cast_nonneg n) hw) (sub_nonneg.mpr hn) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero] at hc
  linarith

theorem prophet_bound (n : ℕ) {t : ℝ} (ht : 0 < t) (hn : (n:ℝ)*t ≤ 1) :
    (n:ℝ)*t*f (I.rate*t)*I.game.P ≤ prophet (anchored n I.d (law I t)) := by
  have hμ := offer_law I ht
  have hi : Integrable I.game.M I.game.sample := Restricted.integrable_M I.hd I.input.2.2.2.2
  have hp : 0 ≤ᵐ[I.game.sample] I.game.M := .of_forall I.game.M_nonneg
  have hg : I.game.P = ∫ z in Ioi 0, exceed I.game.sample I.game.M z := by
    change 0 + (∫ w, I.game.M w ∂I.game.sample) = _
    rw [zero_add]
    exact hi.integral_eq_integral_meas_lt hp
  have hγ : (n:ℝ)*(t*f (I.rate*t)) ≤ 1 := by
    rw [← mul_assoc]
    exact (mul_le_of_le_one_left (f_pos (mul_pos I.hr ht)).le hn).trans
      (f_le_one (mul_pos I.hr ht))
  rw [mul_assoc (n:ℝ) t, hg, prophet_eq n I.hd hμ, ← (prophetTail_spec hμ I.hd n).2,
    ← integral_const_mul]
  refine integral_mono_ae (Integrable.const_mul (exceed_integrable hi hp) _)
    (prophetTail_spec hμ I.hd n).1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  rw [game_tail,prophetTail]
  split_ifs
  · rwa [mul_one]
  · have h := (tprob_unit hμ z).2
    rw [law_tail I ht (le_of_lt hz)] at h ⊢
    exact chord n (weight_pos I ht).le hγ h

end Sharp.IID.Cell
