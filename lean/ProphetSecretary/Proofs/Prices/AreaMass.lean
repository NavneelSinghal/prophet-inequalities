module

public import ProphetSecretary.Proofs.Prices.AreaData
public import ProphetSecretary.Proofs.Games.TrialContactSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Calibration at support points of the distinguished label.
Integrating the derivative of A converts the price area to a difference
of expected shortfalls against the ordinary maximum. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Area
open Game PS

variable {E : Normal} {x : ℝ}

theorem R_mono (h : E.valid) : Monotone (E.G.R 1) := by
  obtain ⟨_,_,hl⟩ := Contact.R_bound h
  exact fun _ _ hxy => sub_nonneg.mp (hl 1 _ _ hxy).1

theorem R_cal (h : E.valid) (hx : 0 < x) (hs : supports E.D x) :
    E.G.R 1 x = c * E.F x ∧
    E.G.R 1 x = c * prob E.ordinary.sample (fun w => E.O w < x) := by
  have he := (cal h).2.2.1 1 (Or.inr ⟨0,active h,rfl⟩) x hx hs
  have hm : Measurable E.O := E.ordinary.measurable_M
  simp_rw [rivals] at he
  constructor
  · rw [he.2]
    exact congrArg (c * ·) ((project h).measureReal_preimage
      (measurableSet_le hm (measurable_const (a := x))).nullMeasurableSet)
  · rw [he.1]
    exact congrArg (c * ·) ((project h).measureReal_preimage
      (measurableSet_lt hm (measurable_const (a := x))).nullMeasurableSet)

theorem R_low (h : E.valid) (hx : 0 < x) (hxa : x ≤ E.a) (hs : supports E.D x) :
    E.G.R 1 x = c * E.q := by
  rw [(R_cal h hx hs).2]
  apply congrArg (c * ·)
  apply measureReal_congr
  filter_upwards [ordinary_gap h] with z hz
  exact ⟨fun hlt => hz.resolve_right (hlt.trans_le hxa).not_ge,fun he => he.symm ▸ hx⟩

theorem R_d (h : E.valid) : E.G.R 1 E.d = c * E.q :=
  R_low h (d_pos h) (d_lt h).le (d_support h)

theorem mass (h : E.valid) (hb : E.d < top E) :
    E.G.R 1 (top E) - E.G.R 1 E.d = (data E).m := by
  rw [(R_cal h ((d_pos h).trans hb) (top_support h)).1,R_d h,← mul_sub]
  rfl

theorem excess (h : E.valid) (x : ℝ) :
    E.G.excess 1 x = ∫ z, pos (x-E.O z) ∂E.ordinary.sample := by
  have hm : Measurable (fun z => pos (x-E.O z)) :=
    (measurable_const.sub E.ordinary.measurable_M).max measurable_const
  unfold Game.excess
  simp_rw [rivals]
  exact integral_pull (project h) hm

theorem excess_int (h : E.valid) (x : ℝ) :
    Integrable (fun z => pos (x-E.O z)) E.ordinary.sample := by
  have := sample_prob (obound h)
  exact ((integrable_const x).sub (integrable_M (obound h))).pos_part

theorem zero_meas (E : Normal) : MeasurableSet {z | E.O z = 0} :=
  measurableSet_eq_fun E.ordinary.measurable_M measurable_const

theorem excess_d (h : E.valid) : E.G.excess 1 E.d = E.q * E.d := by
  rw [excess h,Normal.q,prob,← smul_eq_mul,← setIntegral_const,← integral_indicator (zero_meas E)]
  refine integral_congr_ae ?_
  filter_upwards [ordinary_gap h] with z hz
  by_cases he : E.O z = 0
  · simp [he,pos,(d_pos h).le]
  · simp [he,pos,max_eq_right (sub_nonpos.mpr ((d_lt h).le.trans (hz.resolve_left he)))]

theorem area_eq (h : E.valid) :
    (data E).I = c * (E.G.excess 1 (top E) - E.q * top E) := by
  have hd := Cal.A_deriv (bound h) h.1.1.2.1 h.1.2.1 1
  have hi : IntervalIntegrable (E.G.R 1) volume E.d (top E) := (R_mono h).intervalIntegrable
  have hg (x : ℝ) (hx : supports E.D x) : E.G.gap 1 x = E.G.minGap 1 :=
    ((cal h).1 0 (active h)).2.1 x hx
  have he := (hg _ (top_support h)).trans (hg _ (d_support h)).symm
  rw [gap,gap,excess_d h] at he
  change (∫ x in E.d..top E, E.G.R 1 x - E.G.R 1 E.d) = _
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi,
    intervalIntegral.integral_const,smul_eq_mul,R_d h]
  linarith only [he]

theorem area_weighted (h : E.valid) (hb : E.d < top E) :
    (data E).I = c * ∫ z, (top E-E.O z) * ind (E.O z ∈ Ioc 0 (top E)) ∂E.ordinary.sample := by
  have := sample_prob (obound h)
  have ht := (d_pos h).trans hb
  have hi := (integrable_const (μ := E.ordinary.sample) (top E)).indicator (zero_meas E)
  rw [area_eq h,excess h]
  apply congrArg (c * ·)
  rw [Normal.q,prob,← smul_eq_mul,← setIntegral_const,
    ← integral_indicator (zero_meas E),← integral_sub (excess_int h _) hi]
  apply integral_congr_ae
  filter_upwards with z
  have hn : 0 ≤ E.O z := E.ordinary.M_nonneg z
  simp only [Set.indicator,mem_ofPred_eq,pos,ind,mem_Ioc]
  rcases hn.eq_or_lt with hz|hz
  · simp [← hz,ht.le]
  rcases le_or_gt (E.O z) (top E) with hx|hx
  · simp [hz.ne',hz,hx,sub_nonneg.mpr hx]
  · simp [hz.ne',hx.not_ge,sub_nonpos.mpr hx.le]

end Sharp.Prices.Area
