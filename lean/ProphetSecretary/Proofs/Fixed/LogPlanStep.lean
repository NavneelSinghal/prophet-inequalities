module

public import ProphetSecretary.Proofs.IID.LP
public import ProphetSecretary.Proofs.IID.Ranks
public import ProphetSecretary.Proofs.Games.Approximation

/- The one-slot increment for the restricted game in fix.tex. We use
the finite approximations of conclusion.tex, representing the running
reward by a stream of rare large prizes. -/
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Fixed.LogPlan
open scoped Sharp.PS.Slots
open PS IID.Finite Game.Prize PS.Approximation


variable {ν μ : Law} {B z t : ℝ} {m : ℕ}

def draw (ν : Law) (m : ℕ) := maxLaw ((m : ℝ≥0∞)⁻¹ • (ν + marks 1 (height m)))

def payoff (ν : Law) (z : ℝ) := ∫ y, pos (y-z) ∂ν

theorem payout_int (hν : positiveMarks ν B) (z : ℝ) :
    Integrable (fun y => pos (y-z)) ν := by
  have : IsFiniteMeasure ν := ⟨hν.1⟩
  refine Integrable.of_bound (C := pos (B-z))
    (((measurable_id.sub measurable_const).max measurable_const).aestronglyMeasurable) ?_
  filter_upwards [hν.2] with y hy
  rw [Real.norm_of_nonneg (show 0 ≤ pos (y-z) from le_max_right _ _)]
  exact max_le_max (sub_le_sub hy.2 le_rfl) le_rfl

theorem payoff_cont (hν : positiveMarks ν B) : Continuous (payoff ν) := by
  have : IsFiniteMeasure ν := ⟨hν.1⟩
  refine continuous_iff_continuousAt.mpr fun x => ?_
  refine continuousAt_of_dominated (bound := fun _ => pos (B-(x-1))) ?_ ?_ (integrable_const _) ?_
  · exact .of_forall fun z => (payout_int hν z).aestronglyMeasurable
  · filter_upwards [eventually_gt_nhds (show x-1 < x by linarith)] with z hz
    filter_upwards [hν.2] with y hy
    rw [Real.norm_of_nonneg (show 0 ≤ pos (y-z) from le_max_right _ _)]
    exact max_le_max (sub_le_sub hy.2 hz.le) le_rfl
  · exact .of_forall fun y => ((continuous_const.sub continuous_id).max continuous_const).continuousAt

theorem step_payoff (hμ : Offer μ) (z : ℝ) : step μ z - z = payoff μ z := by
  let := hμ.1
  have hi := integral_sub (step_integrable hμ z) (integrable_const z)
  rw [integral_const,probReal_univ,one_smul] at hi
  refine hi.symm.trans (integral_congr_ae (Eventually.of_forall fun y => ?_))
  change max y z - z = max (y-z) 0
  rw [← sub_self z, max_sub_sub_right]

theorem step_anti (hμ : Offer μ) : Antitone (fun z => step μ z-z) := by
  let := hμ.1
  have hi (z : ℝ) : Integrable (fun y => pos (y-z)) μ :=
    (hμ.2.2.sub (integrable_const _)).sup (integrable_const _)
  intro x y hxy
  simp only [step_payoff hμ]
  exact integral_mono (hi _) (hi _) (fun _ => max_le_max (sub_le_sub le_rfl hxy) le_rfl)

private theorem payoff_tail (hν : Integrable (fun y => pos (y-z)) ν) :
    IntegrableOn (exceed ν (fun y => pos (y-z))) (Ioi 0) ∧
    payoff ν z = ∫ t in Ioi (0:ℝ), exceed ν (fun y => pos (y-z)) t := by
  have hn : 0 ≤ᵐ[ν] (fun y => pos (y-z)) := .of_forall fun _ => le_max_right _ _
  exact ⟨exceed_integrable hν hn,hν.integral_eq_integral_meas_lt hn⟩

private theorem slot_tail [IsFiniteMeasure ν] (hm : 1 ≤ m) (hz : 0 ≤ z) (ht : 0 < t) :
    let b := exceed ν (fun y => pos (y-z)) t
    let a := exceed (maxLaw ((m:ℝ≥0∞)⁻¹ • ν)) (fun y => pos (y-z)) t
    exp (-(ν.real univ / m))*b ≤ m*a ∧ m*a ≤ b := by
  have hn : (0:ℝ) < m := by positivity
  have : IsFiniteMeasure ((m:ℝ≥0∞)⁻¹ • ν) :=
    ⟨by
      rw [smul_apply,smul_eq_mul]
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by positivity)) (measure_lt_top _ _)⟩
  let b := ν.real (Ioi (t+z))
  have hb : b ≤ ν.real univ := measureReal_mono (subset_univ _)
  have he : {y | t < pos (y-z)} = Ioi (t+z) := by
    ext y
    simp [pos,lt_max_iff,ht.not_gt,lt_sub_iff_add_lt]
  dsimp only [exceed]
  have hc : (maxLaw ((m:ℝ≥0∞)⁻¹ • ν)).real (Ioi (t+z)) =
      1-exp (-((m:ℝ≥0∞)⁻¹ • ν).real (Ioi (t+z))) := by
    rw [← compl_Iic,probReal_compl_eq_one_sub measurableSet_Iic,compl_Iic,measureReal_def,
      Slots.maxLaw_Iic _ (add_nonneg ht.le hz), ENNReal.toReal_ofReal (exp_pos _).le]
  rw [he,hc]
  have hs : ((m:ℝ≥0∞)⁻¹ • ν).real (Ioi (t+z)) = b / m := by
    simp [b,measureReal_def,div_eq_inv_mul]
  rw [hs]
  constructor
  · have h1 := mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hb hn.le)))
      (show 0 ≤ b from measureReal_nonneg)
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b/m)) (exp_pos (-(b/m))).le
    rw [← exp_add,neg_add_cancel,exp_zero] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hn.le
    field_simp at h3
    exact h1.trans (by linarith only [h3])
  · have h1 := Real.add_one_le_exp (-(b/m))
    field_simp at h1
    change (m:ℝ)*(1-exp (-(b/m))) ≤ b
    linarith only [h1]


theorem step_bound (hν : positiveMarks ν B) (hB : 0 ≤ B) (hm : 1 ≤ m) (hz : 0 ≤ z) :
    let μ := maxLaw ((m:ℝ≥0∞)⁻¹ • ν)
    exp (-(ν.real univ / m))*payoff ν z ≤ m*(step μ z-z) ∧ m*(step μ z-z) ≤ payoff ν z := by
  let μ := maxLaw ((m:ℝ≥0∞)⁻¹ • ν)
  have hμ : Offer μ :=
    (Slots.maxLaw_offer (hν.smul (ENNReal.inv_lt_top.mpr (by positivity))) hB).1
  let := hμ.1
  have : IsFiniteMeasure ν := ⟨hν.1⟩
  have ha := payoff_tail (ν:=μ) (z:=z)
    ((hμ.2.2.sub (integrable_const z)).sup (integrable_const 0))
  have hb := payoff_tail (payout_int hν z)
  dsimp only
  rw [step_payoff hμ,ha.2,hb.2,← integral_const_mul,← integral_const_mul]
  constructor
  · refine integral_mono_ae (hb.1.const_mul _) (ha.1.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (slot_tail (ν := ν) hm hz ht).1
  · refine integral_mono_ae (ha.1.const_mul _) hb.1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (slot_tail (ν := ν) hm hz ht).2

theorem draw_offer (hν : positiveMarks ν B) : ∀ᶠ m in atTop, Offer (draw ν m) := by
  filter_upwards [eventually_ge_atTop 1,
    height_limit.eventually (eventually_gt_atTop (max 0 B))] with m hm hH
  obtain ⟨hp,hB⟩ := max_lt_iff.mp hH
  exact (Slots.maxLaw_offer ((augmented hν hB.le 1 hp).smul
    (ENNReal.inv_lt_top.mpr (by positivity))) hp.le).1

theorem step_limit (hν : positiveMarks ν B) {x : ℕ → ℝ}
    (hx : Tendsto x atTop (𝓝 z)) (hx0 : ∀ᶠ m in atTop, 0 ≤ x m) :
    Tendsto (fun m => m * (step (draw ν m) (x m)-x m)) atTop (𝓝 (1 + payoff ν z)) := by
  have hz := hx.div_atTop height_limit
  have hp := ((tendsto_const_nhds (x:=(1:ℝ))).sub hz).add
    ((payoff_cont hν).continuousAt.tendsto.comp hx)
  rw [sub_zero] at hp
  have hq := (((height_limit.const_div_atTop (1:ℝ)).const_add (ν.real univ)).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))).neg.rexp
  rw [neg_zero,exp_zero] at hq
  have hl := hq.mul hp
  rw [one_mul] at hl
  have estimates : ∀ᶠ m in atTop,
      let a := 1-x m/height m + payoff ν (x m)
      let b := (m:ℝ)*(step (draw ν m) (x m)-x m)
      exp (-((ν.real univ + 1/height m)/m))*a ≤ b ∧ b ≤ a := by
    filter_upwards [eventually_ge_atTop 1, hx0, hx.eventually (eventually_lt_nhds
      (show z < z+1 by linarith)), height_limit.eventually
      (eventually_gt_atTop (max (max 0 B) (z+1)))] with m hm h0 h1 hH
    obtain ⟨⟨hpH,hBH⟩,hzH⟩ := (and_congr_left' (max_lt_iff)).mp (max_lt_iff.mp hH)
    have : IsFiniteMeasure ν := ⟨hν.1⟩
    have : IsFiniteMeasure (marks 1 (height m)) := ⟨(marks_pos 1 hpH).1⟩
    have he : payoff (ν + marks 1 (height m)) (x m) = 1-x m/height m + payoff ν (x m) := by
      rw [payoff,integral_add_measure (payout_int hν _) (payout_int (marks_pos 1 hpH) _),
        marks,integral_smul_measure,integral_dirac,smul_eq_mul,
        ENNReal.toReal_ofReal (by positivity),pos,max_eq_left (sub_nonneg.mpr (h1.trans hzH).le),
        payoff]
      field_simp
      ring
    have hs := step_bound (augmented hν hBH.le 1 hpH) hpH.le hm h0
    rw [he,measureReal_add_apply,marks_total zero_le_one hpH] at hs
    exact hs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hp
    (estimates.mono fun _ h => h.1) (estimates.mono fun _ h => h.2)

end Sharp.Fixed.LogPlan
