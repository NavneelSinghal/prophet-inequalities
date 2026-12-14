module

public import ProphetSecretary.Proofs.Prices.DensityMomentOne
import all ProphetSecretary.Proofs.Games.TrialCutoffTotal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single ordinary label, ran.tex:671–706. Its expected excess is
the integral of its strict tail. Integrating a nonnegative square gives
the required Cauchy–Schwarz estimate, including a zero length interval. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Prices.Density

variable {μ : Law} {a V : ℝ}

def logTail (μ : Law) (x : ℝ) := -log (1-μ.real (Ioi x))

theorem tail_mem [IsFiniteMeasure μ] (hp : μ.real (Ioi 0) < 1)
    {x : ℝ} (hx : 0 ≤ x) : μ.real (Ioi x) ∈ Ico 0 1 :=
  ⟨measureReal_nonneg,(measureReal_mono (Ioi_subset_Ioi hx)).trans_lt hp⟩

theorem logTail_int [IsFiniteMeasure μ] (hp : μ.real (Ioi 0) < 1)
    (ha : 0 ≤ a) (hv : a ≤ V) : IntervalIntegrable (logTail μ) volume a V := by
  apply AntitoneOn.intervalIntegrable
  rw [uIcc_of_le hv]
  intro s hs t _ hst
  exact neg_le_neg (log_le_log (sub_pos.mpr (tail_mem hp (ha.trans hs.1)).2)
    (sub_le_sub_left (measureReal_mono (Ioi_subset_Ioi hst)) _))

private theorem tail_int_eq (ho : Offer μ) (hV : ∀ᵐ y ∂μ, y ≤ V) (ha : 0 ≤ a)
    (hv : a ≤ V) (hl : ∀ᵐ y ∂μ, y = 0 ∨ a ≤ y) :
    (∫ y, y ∂μ) - μ.real (Ioi 0) * a = ∫ x in a..V, μ.real (Ioi x) := by
  have := ho.1
  have he : (∫ y, y ∂μ) - μ.real (Ioi 0) * a = ∫ y, max (y-a) 0 ∂μ := by
    rw [← smul_eq_mul,← integral_indicator_const _ measurableSet_Ioi,
      ← integral_sub (f := fun y => y) ho.2.2 ((integrable_const _).indicator measurableSet_Ioi)]
    apply integral_congr_ae
    filter_upwards [ho.2.1,hl] with y hy hy'
    rcases hy.eq_or_lt with he|he
    · change 0 = y at he
      simp [← he,max_eq_right (neg_nonpos.mpr ha)]
    · change 0 < y at he
      rw [indicator_of_mem (show y ∈ Ioi (0:ℝ) from he),
        max_eq_left (sub_nonneg.mpr (hy'.resolve_left he.ne'))]
  rw [he,← PS.Cutoff.tail_eq hV ha,PS.Cutoff.tail,setIntegral_indicator measurableSet_Ioi,
    Ioc_inter_Ioi,max_eq_right ha,intervalIntegral.integral_of_le hv]

private theorem integral_sq {p f : ℝ → ℝ} (hv : a ≤ V)
    (hp : IntervalIntegrable p volume a V) (hf : IntervalIntegrable f volume a V)
    (hl : ∀ x ∈ Icc a V, p x+(p x)^2/2 ≤ f x) :
    let v := ∫ x in a..V, p x
    v^2 ≤ 2*(V-a)*((∫ x in a..V, f x)-v) := by
  rcases hv.eq_or_lt with rfl|hlt
  · simp
  let v := ∫ x in a..V, p x
  let D := V-a
  have hd : 0 < D := sub_pos.mpr hlt
  have aux (x : ℝ) (hx : x ∈ Icc a V) :
      2*D*v*p x - v^2 ≤ 2*D^2*(f x-p x) := by
    linarith only [mul_le_mul_of_nonneg_left (hl x hx) (sq_nonneg D),sq_nonneg (D*p x-v)]
  have he := intervalIntegral.integral_mono_on hv
    ((hp.const_mul (2*D*v)).sub (intervalIntegrable_const (c := v^2)))
    ((hf.sub hp).const_mul (2*D^2)) aux
  rw [intervalIntegral.integral_sub (hp.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hf hp] at he
  apply le_of_mul_le_mul_left _ hd
  dsimp only [v,D] at *
  linarith only [he]

theorem source_moment (ho : Offer μ) (hV : ∀ᵐ y ∂μ, y ≤ V) (ha : 0 ≤ a)
    (hv : a ≤ V) (hl : ∀ᵐ y ∂μ, y = 0 ∨ a ≤ y) (hp : μ.real (Ioi 0) < 1) :
    let v := (∫ y, y ∂μ) - μ.real (Ioi 0) * a
    let N := ∫ x in a..V, logTail μ x
    0 ≤ v ∧ v ≤ N ∧ v^2 ≤ 2*(V-a)*(N-v) := by
  have := ho.1
  have ht : IntervalIntegrable (fun x => μ.real (Ioi x)) volume a V :=
    (show Antitone (fun x => μ.real (Ioi x)) from
      fun _ _ hxy => measureReal_mono (Ioi_subset_Ioi hxy)).intervalIntegrable
  have hf := logTail_int hp ha hv
  have hh (x : ℝ) (hx : x ∈ Icc a V) :
      μ.real (Ioi x) + (μ.real (Ioi x))^2/2 ≤ logTail μ x :=
    neglog_ge (tail_mem hp (ha.trans hx.1))
  dsimp only
  rw [tail_int_eq ho hV ha hv hl]
  refine ⟨intervalIntegral.integral_nonneg hv (fun _ _ => measureReal_nonneg),
    intervalIntegral.integral_mono_on hv ht hf (fun x hx => ?_), integral_sq hv ht hf hh⟩
  exact (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by norm_num))).trans (hh x hx)

end Sharp.Prices.Density
