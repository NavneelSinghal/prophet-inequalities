module

public import ProphetSecretary.Proofs.Fixed.RawData
public import ProphetSecretary.Proofs.Fixed.RawScalar
public import ProphetSecretary.Proofs.Fixed.RawB
public import ProphetSecretary.Proofs.Fixed.RawReach
public import ProphetSecretary.Proofs.Games.MassReduction
import all ProphetSecretary.Proofs.Prices.OrdinaryK
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The cutoff of the original log measure, fix.tex:909–1004. If the
bound on the first-offer expression lay strictly below d up to b, the
probability of accepting d would already exceed its calibrated value. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Fixed
open PS Prices.Area

variable {E : Normal}

private theorem raw_cap (h : E.valid) (hd : E.constant) :
    E.G.V-E.d ≤ Hcap E.rate E.d := by
  have hm := Moment.maximum_upper h
  rw [show E.D = Measure.dirac E.d from hd, integral_dirac] at hm
  have hv := h.1.2.2
  rw [h.2.2.2.2.1] at hv
  have hq := q_range h
  have hn : 0 ≤ 1 + (E.G.V - (E.G.V-E.d)*E.q) := by
    linarith only [mul_nonneg (sub_nonneg.mpr ((d_lt h).le.trans (Mass.a_le_V h)))
      (sub_nonneg.mpr hq.2.le),d_pos h]
  have hc : c ≤ 0.723 := first_bound.2.1.trans first_bound.2.2.le
  have hk := hv.le.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hm)
    c_pos.le).trans (mul_le_mul_of_nonneg_right hc hn))
  rw [Hcap,success,Normal.rate,neg_neg,exp_log hq.1,le_div_iff₀ (by linarith [hq.1])]
  linarith only [hk]

private theorem raw_bounds (h : E.valid) : rawG E ∈ Icc 1 (1 + E.rate*(E.G.V-E.d)) := by
  have ha := Mass.a_le_V h
  have hv := (bound h).1
  have hr : 0 < E.rate := neg_pos.mpr (log_neg (q_range h).1 (q_range h).2)
  have hlo : E.rate * E.a ≤ E.KO := by
    rw [Prices.Ordinary.K_split h ha]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg ha
      (fun x hx => (Prices.Ordinary.ell_mem h (((d_pos h).trans (d_lt h)).le.trans hx.1)).1))
  have hhi : E.KO ≤ E.rate * E.G.V := by
    change (∫ x in (0:ℝ)..E.G.V, Prices.Ordinary.ell E x) ≤ _
    refine (intervalIntegral.integral_mono_on hv (Prices.Ordinary.ell_int h le_rfl hv)
      intervalIntegrable_const (fun _ hx => (Prices.Ordinary.ell_mem h hx.1).2)).trans_eq ?_
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_comm]
  unfold rawG
  exact ⟨le_add_of_nonneg_right (sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_left (d_lt h).le hr.le).trans hlo)),
    add_le_add le_rfl (by rw [mul_sub]; exact sub_le_sub hhi le_rfl)⟩

private theorem raw_threshold (h : E.valid) :
    E.d ≤ (1+odds E.rate/2)*(log (1+0.723*E.rate)/E.rate) +
      min (odds E.rate*(E.G.V-E.d)) (exp E.rate*(rawG E-1)) := by
  let b := log (1+0.723*E.rate)/E.rate
  have hq := q_range h
  have hr : 0 < E.rate := neg_pos.mpr (log_neg hq.1 hq.2)
  have hp : 1 < 1+0.723*E.rate := by linarith
  have hb : b ∈ Ioc (0:ℝ) 1 := by
    refine ⟨div_pos (log_pos hp) hr,(div_le_iff₀ hr).mpr ?_⟩
    linarith [log_le_sub_one_of_pos (zero_lt_one.trans hp)]
  have he : exp (E.rate*b) = 1+0.723*E.rate := by
    rw [show E.rate*b = log (1+0.723*E.rate) from mul_div_cancel₀ _ hr.ne',
      exp_log (zero_lt_one.trans hp)]
  by_contra! hlt
  have hx : ∀ S ⊆ E.ordinary.active, ∀ s ∈ Ioc (0:ℝ) b, E.B S s < E.d := by
    intro S hS s hs
    have hc := Bcap h hS (show s ∈ Ioc (0:ℝ) 1 from ⟨hs.1,hs.2.trans hb.2⟩)
    rw [mul_comm E.d E.rate,show E.KO - E.rate*E.d = rawG E - 1 by unfold rawG; ring] at hc
    have hn : 0 ≤ 1+odds E.rate/2 := by unfold odds; linarith [exp_pos E.rate]
    exact hc.trans_lt ((add_le_add ((mul_le_mul_of_nonneg_right hs.2 hn).trans_eq
      (mul_comm _ _)) le_rfl).trans_lt hlt)
  have hs := raw_reach h hb hx
  rw [he,add_sub_cancel_left,mul_div_assoc,mul_div_cancel_right₀ _ hr.ne',mul_comm] at hs
  exact (mul_lt_mul_of_pos_right (first_bound.2.1.trans_lt first_bound.2.2) hq.1).not_ge hs

theorem raw_cutoff (h : E.valid) (hd : E.constant) (hl : E.rate ∈ Icc 0.04 0.65)
    (hc : 0.72 ≤ c) :
    0.72*exp (-E.rate) ≤ E.d ∧ E.G.V-E.d ≤ Hcap E.rate E.d ∧ 1 ≤ rawG E ∧
    ∃ a ∈ Icc (0.1:ℝ) 0.9, E.d = rawG E*u E.rate a := by
  have hlow : 0.72*exp (-E.rate) ≤ E.d := by
    rw [Normal.rate,neg_neg,exp_log (q_range h).1]
    exact (mul_le_mul_of_nonneg_right hc (q_range h).1.le).trans
      ((R_d h).symm.le.trans (R_le h (d_pos h).le))
  have hh : E.G.V-E.d ∈ Icc 0 (Hcap E.rate E.d) :=
    ⟨sub_nonneg.mpr ((d_lt h).le.trans (Mass.a_le_V h)),raw_cap h hd⟩
  have hg := raw_bounds h
  exact ⟨hlow,hh.2,hg.1,raw_scalar hl hlow hh hg (raw_threshold h)⟩

end Sharp.Fixed
