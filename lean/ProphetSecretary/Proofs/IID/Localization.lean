module

public import ProphetSecretary.Proofs.IID.Prophet
public import ProphetSecretary.Proofs.IID.PoissonReduction
import Mathlib.Tactic.Linarith

/-! The analytic part of iid/lower-bound.tex, Proposition localize (lines 343–358).
The comparison outside the small interval and the Poisson upper bound are
separate hypotheses, so no numerical certificate is needed in this file. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped Sharp.Cloud

namespace Sharp.IID
namespace Ranked

/-- On the excess over the constant, the prophet's density multiplied by
the arrival rate is bounded by one. -/
theorem rate_mul_prophet_le (I : Ranked) (h : I.rate ≤ 1) :
    I.rate * I.game.P ≤ ∫ v, I.x v ∂I.ranks := by
  have hx : Integrable I.x I.ranks := I.finite
  have hi := I.win_integrable.mul_const I.d
  have hc : Integrable (fun _ => I.d) I.ranks := integrable_const _
  have hb : (∫ v, I.rate * (win v * I.x v - win v * I.d) ∂I.ranks) ≤
      ∫ v, I.x v - I.d ∂I.ranks := by
    refine integral_mono_ae ((I.win_weight_integrable.sub hi).const_mul _) (hx.sub hc) ?_
    filter_upwards [I.win_bound, I.higher] with v hv hxd
    have hw : win v ≤ 1 := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hv)
    have hw' : I.rate * win v ≤ 1 :=
      (mul_le_of_le_one_left (win_nonneg v) h).trans hw
    change I.rate * (win v * I.x v - win v * I.d) ≤ I.x v - I.d
    rw [← mul_sub, ← mul_assoc]
    exact mul_le_of_le_one_left (sub_nonneg.mpr hxd.le) hw'
  rw [integral_const_mul, integral_sub I.win_weight_integrable hi, integral_mul_const,
    I.win_total, integral_sub hx hc, integral_const, I.ranks_total, smul_eq_mul] at hb
  rw [I.prophet_value]
  linarith only [hb]

/-- Here H is the scaled surplus from lower-bound.tex:271 and hm is the
first conclusion of the mass identity. -/
theorem ratio_of_surplus {I : Ranked} {r : Policy} {g H : ℝ} (h : I.rate ≤ 1)
    (hm : I.earn r = g*I.game.P + (1-g-I.miss r)/I.rate * (∫ v, I.x v ∂I.ranks))
    (hH : H = I.rate * (1-g-I.miss r)) (hp : 0 ≤ H) (hv : I.earn r ≤ I.game.V) :
    g + H/I.rate ≤ I.ratio := by
  have he : H/I.rate = 1-g-I.miss r := by
    rw [hH, mul_div_cancel_left₀ _ I.hr.ne']
  have hn : 0 ≤ (1-g-I.miss r)/I.rate := by
    rw [← he]
    exact div_nonneg (div_nonneg hp I.hr.le) I.hr.le
  apply (le_div_iff₀ I.prophet_pos).mpr
  apply le_trans _ hv
  rw [hm, add_mul, he]
  apply add_le_add_right
  calc
    _ = (1-g-I.miss r)/I.rate * (I.rate * I.game.P) := by
      rw [← mul_assoc, div_mul_cancel₀ _ I.hr.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (I.rate_mul_prophet_le h) hn

end Ranked

private theorem restrict_rates {s : Set ℝ} (h : infRates univ < upper)
    (hout : ∀ I : Ranked, I.rate ∉ s → upper ≤ I.ratio) :
    infRates univ = infRates s := by
  have hb (t : Set ℝ) : BddBelow {z : ℝ | ∃ I : Ranked, I.rate ∈ t ∧ z = I.ratio} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨I, _, rfl⟩
    exact I.ratio_nonneg
  obtain ⟨J⟩ := Ranked.exists_ranked
  have hall : {z : ℝ | ∃ I : Ranked, I.rate ∈ (univ : Set ℝ) ∧ z = I.ratio}.Nonempty :=
    ⟨J.ratio, J, mem_univ _, rfl⟩
  obtain ⟨_, ⟨K, _, rfl⟩, hK⟩ := exists_lt_of_csInf_lt hall h
  have hk : K.rate ∈ s := by_contra fun hn => hK.not_ge (hout K hn)
  apply le_antisymm
  · refine le_csInf ⟨K.ratio, K, hk, rfl⟩ ?_
    rintro _ ⟨I, _, rfl⟩
    exact csInf_le (hb univ) ⟨I, mem_univ _, rfl⟩
  · refine le_csInf hall ?_
    rintro _ ⟨I, _, rfl⟩
    by_cases hi : I.rate ∈ s
    · exact csInf_le (hb s) ⟨I, hi, rfl⟩
    · exact (csInf_le (hb s) ⟨K, hk, rfl⟩).trans (hK.le.trans (hout I hi))

/-- Once a strict upper bound for CP excludes every rate outside the
anchor interval, the same infimum is obtained in either restricted set. -/
theorem localize_of_gap (hCP : CP = infRates univ) (hu : CP < upper)
    (hout : ∀ I : Ranked, ¬ |I.rate-anchorRate| < 1/10^13 → upper ≤ I.ratio) :
    infRates univ = infRates {l | |l-anchorRate| < 1/10^13} ∧
    infRates univ = infRates (Iic 0.410) := by
  rw [hCP] at hu
  refine ⟨restrict_rates hu hout, restrict_rates hu ?_⟩
  intro I hi
  apply hout
  intro he
  apply hi
  rw [mem_Iic]
  have h := (abs_lt.mp he).2
  unfold anchorRate at h
  linarith only [h]

end Sharp.IID
