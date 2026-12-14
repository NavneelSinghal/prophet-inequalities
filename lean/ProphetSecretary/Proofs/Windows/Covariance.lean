module

public import ProphetSecretary.Proofs.Windows.Mass

/-! The covariance comparison in win.tex:390–400 in the original time
variable. Relative to the score variable, the Jacobian contributes S/g.
The two monotone factors here are S and the decreasing density divided by B. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Profile
open Percentile Length

lemma covariance {a b : ℝ} (hab : a ≤ b) {f w : Fn} (hf : Continuous f)
    (hm : MonotoneOn f (Icc a b)) (hw : AntitoneOn w (Icc a b)) :
    (b-a) * (∫ t in a..b, f t * w t) ≤ (∫ t in a..b, f t) * (∫ t in a..b, w t) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have hp := sub_pos.mpr hab
  have hi := hf.intervalIntegrable (μ := volume) a b
  have hj : IntervalIntegrable w volume a b := (show AntitoneOn w (uIcc a b)
    by rwa [uIcc_of_le hab.le]).intervalIntegrable
  have hm' : (∫ t in a..b, f t) / (b-a) ∈ Icc (f a) (f b) := by
    constructor
    · apply (le_div_iff₀ hp).mpr
      simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
        intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hi
          (fun t ht => hm (left_mem_Icc.mpr hab.le) ht ht.1)
    · apply (div_le_iff₀ hp).mpr
      simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
        intervalIntegral.integral_mono_on hab.le hi intervalIntegrable_const
          (fun t ht => hm ht (right_mem_Icc.mpr hab.le) ht.2)
  obtain ⟨c,hc,he⟩ := intermediate_value_Icc hab.le hf.continuousOn hm'
  have eq := (eq_div_iff hp.ne').mp he
  have h : (∫ t in a..b, f t * w t) ≤
      ∫ t in a..b, (f c * w t + w c * (f t - f c)) := by
    apply intervalIntegral.integral_mono_on hab.le (hj.continuousOn_mul hf.continuousOn)
      ((hj.const_mul _).add ((hi.sub intervalIntegrable_const).const_mul _))
    intro t ht
    rcases le_total t c with hl | hl
    · nlinarith [mul_nonneg (sub_nonneg.mpr (hm ht hc hl)) (sub_nonneg.mpr (hw ht hc hl))]
    · nlinarith [mul_nonneg (sub_nonneg.mpr (hm hc ht hl)) (sub_nonneg.mpr (hw hc ht hl))]
  rw [intervalIntegral.integral_add (hj.const_mul _) ((hi.sub intervalIntegrable_const).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul, ← eq, mul_comm (b-a), sub_self, mul_zero, add_zero] at h
  rw [← eq, mul_comm (f c), mul_assoc]
  exact mul_le_mul_of_nonneg_left h hp.le

variable {n : ℕ} {A : System n} (ha : A.base) (i : Fin n)

def hazard (A : System n) (i : Fin n) (s : ℝ) := density A i s / A.B i s

include ha

lemma hazard_anti : AntitoneOn (hazard A i) (Ici 0) := by
  intro x hx y _ hxy
  exact (div_le_div_of_nonneg_left (density_unit A i y).1 (Bpos ha i hx)
    ((regular ha).bound.B_mono i hxy)).trans (div_le_div_of_nonneg_right
      ((tail_anti (A.length i ∘ A.Q i)) hxy) (Bpos ha i hx).le)

lemma logB_lip {a b : ℝ} (ha' : 0 ≤ a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (fun t => log (A.B i t)) a b := by
  have hb := Bpos ha i (show 0 ≤ (0:ℝ) from le_rfl)
  have hl := (regular ha).bound.B_lipschitz i
  apply LipschitzOnWith.absolutelyContinuousOnInterval
    (K := ⟨(A.B i 0)⁻¹, inv_nonneg.mpr hb.le⟩)
  rw [uIcc_of_le hab]
  apply LipschitzOnWith.of_le_add_mul
  intro x hx y hy
  have hpx := Bpos ha i (ha'.trans hx.1)
  have hpy := Bpos ha i (ha'.trans hy.1)
  change log (A.B i x) ≤ log (A.B i y) + (A.B i 0)⁻¹ * dist x y
  rw [← sub_le_iff_le_add', ← log_div hpx.ne' hpy.ne', inv_mul_eq_div]
  refine (log_le_sub_one_of_pos (div_pos hpx hpy)).trans ?_
  rw [div_sub_one hpy.ne']
  have h := hl.dist_le_mul x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq (A.B i x)] at h
  exact (div_le_div_of_nonneg_right ((le_abs_self _).trans h) hpy.le).trans
    (div_le_div_of_nonneg_left dist_nonneg hb ((regular ha).bound.B_mono i (ha'.trans hy.1)))

lemma hazard_integral {a b : ℝ} (ha' : 0 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, hazard A i t) = log (A.B i b) - log (A.B i a) := by
  rw [← (logB_lip ha i ha' hab).integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(density_int A i a b).ae_hasDerivAt_integral] with t ht ht'
  have hmem := uIoc_subset_uIcc ht'
  have h : HasDerivAt (A.B i) (density A i t) t := by
    rw [(regular ha).bound.B_primitive i a]
    exact (ht hmem a (by simp)).const_add _
  rw [uIcc_of_le hab] at hmem
  exact (h.log (Bpos ha i (ha'.trans hmem.1)).ne').deriv.symm

lemma hazard_weighted {y : ℝ} (hy : y ∈ unit) :
    (∫ v in A.time y..A.time 1, A.S v * hazard A i v) = A.g * excess A y i := by
  have h := (regular ha).bound
  have hy0 := time_nonneg ha hy
  have ht := time_mono ha hy ⟨zero_le_one, le_rfl⟩ hy.2
  have eq : (∫ v in A.time y..A.time 1, A.S v * hazard A i v) =
      ∫ v in A.time y..A.time 1, A.others i v * density A i v := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le ht] at hv
    have hp := (Bpos ha i (hy0.trans hv.1)).ne'
    simp only [System.S, System.others, hazard]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc, mul_div_cancel₀ _ hp]
  rw [eq, density, tail_integral (h.meas i) (h.others_cont i) ht, excess, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  simp only [Function.comp_apply, min_eq_right (duration_le ha i u)]
  rcases le_total (A.length i (A.Q i u)) (A.time y) with hd | hd
  · have hx := le_of_not_gt (mt (duration_iff ha i u hy).mpr hd.not_gt)
    rw [max_eq_left hd, intervalIntegral.integral_same, pos, max_eq_right (sub_nonpos.mpr hx), mul_zero]
  · have hx : A.x i y ≤ A.Q i u := by
      have hh := ((regular ha).strict i).monotoneOn hy0 (h.bound i u).1 hd
      unfold primitive at hh
      rw [(ha.2.2.2.1 i).2.2.2.2 _ (Key.score_unit A ha.2.1 i u), mul_comm] at hh
      exact (div_le_iff₀ (regular ha).hg.1).mpr hh
    have hi := (h.others_cont i).intervalIntegrable (μ := volume)
    rw [max_eq_right hd, ← intervalIntegral.integral_interval_sub_left (hi 0 _) (hi 0 _),
      (ha.2.2.2.1 i).2.2.2.2 _ (Key.score_unit A ha.2.1 i u),
      pos, max_eq_left (sub_nonneg.mpr hx), mul_sub, System.x, mul_div_cancel₀ _ (regular ha).hg.1.ne']

lemma B_exp {y b : ℝ} (hy : y ∈ Ioo (0:ℝ) 1)
    (hb : b*(1-y) ≤ A.time 1 - A.time y) :
    A.B i (A.time y) ≤ exp (-b * excess A y i) := by
  have hy' := Ioo_subset_Icc_self hy
  have ha' := time_nonneg ha hy'
  have hone : (1:ℝ) ∈ unit := ⟨zero_le_one, le_rfl⟩
  have ht := time_mono ha hy' hone hy.2.le
  have hsub : Icc (A.time y) (A.time 1) ⊆ Ici 0 := fun _ h => ha'.trans h.1
  have h := covariance ht (S_cont ha) ((S_mono ha).mono hsub) ((hazard_anti ha i).mono hsub)
  have he : A.B i (A.time 1) = 1 := by
    have eq (u : ℝ) : pos (A.length i (A.Q i u) - A.time 1) = 0 :=
      max_eq_right (sub_nonpos.mpr (duration_le ha i u))
    simp [System.B, eq]
  have hi := (S_cont ha).intervalIntegrable (μ := volume)
  rw [hazard_weighted ha i hy', hazard_integral ha i ha' ht, he, log_one, zero_sub,
    ← intervalIntegral.integral_interval_sub_left (hi 0 _) (hi 0 _)] at h
  change _ ≤ (clock A (A.time 1) - clock A (A.time y)) * _ at h
  rw [(time_spec ha hone).2, (time_spec ha hy').2, ← mul_sub] at h
  have hg := (regular ha).hg.1
  have hp := Bpos ha i ha'
  apply (Real.log_le_iff_le_exp hp).mp
  have hmul := (mul_le_mul_of_nonneg_right hb
    (mul_nonneg hg.le (excess_nonneg (A := A) i y))).trans h
  have hpos := mul_pos hg (sub_pos.mpr hy.2)
  apply le_of_mul_le_mul_left _ hpos
  linarith only [hmul]

end Sharp.Windows.Profile
