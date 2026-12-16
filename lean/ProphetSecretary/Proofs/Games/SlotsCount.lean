module

public import ProphetSecretary.Proofs.Games.SlotsMaximum
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real ProbabilityTheory Filter
open scoped ENNReal NNReal Classical Topology Sharp.Cloud

namespace Sharp.PS.Slots
open Game

abbrev clocksLaw (m : ℕ) := Measure.pi (fun _ : Fin m => uniform)
def pending (s : ℝ) : ℝ → ℝ := (Ioi (1-s)).indicator 1

variable {s : ℝ}

theorem pending_mean (hs : s ∈ Icc 0 1) :
    (∫ t, pending s t ∂uniform) = s := by
  have he : Ioi (1-s) ∩ Ioc (0:ℝ) 1 = Ioc (1-s) 1 := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(sub_nonneg.mpr hs.2).trans_lt h.1,h.2⟩⟩
  rw [pending, integral_indicator_one measurableSet_Ioi, uniform, measureReal_restrict_apply
    measurableSet_Ioi, he, volume_real_Ioc, sub_sub_cancel, max_eq_left hs.1]

theorem pending_memLp (s : ℝ) : MemLp (pending s) 2 uniform :=
  (memLp_const (1:ℝ)).indicator measurableSet_Ioi.nullMeasurableSet

theorem pending_variance (hs : s ∈ Icc 0 1) :
    Var[pending s; uniform] = s * (1-s) := by
  have he : (pending s) ^ 2 = pending s := by
    ext t
    simp [pending, Set.indicator]
  rw [variance_eq_sub (pending_memLp s), he, pending_mean hs]
  ring

theorem clockCount_le {m : ℕ} (s : ℝ) (t : Fin m → ℝ) : clockCount m s t ≤ m := by
  simpa [clockCount] using Finset.card_filter_le Finset.univ (fun i => 1-s < t i)

theorem clockCount_eq_sum {m : ℕ} (s : ℝ) (t : Fin m → ℝ) :
    (clockCount m s t : ℝ) = ∑ i, pending s (t i) := by
  simp [pending, Set.indicator, Finset.sum_boole, clockCount]

theorem clockCount_memLp (m : ℕ) (s : ℝ) :
    MemLp (fun t => (clockCount m s t : ℝ)) 2 (clocksLaw m) := by
  simp_rw [clockCount_eq_sum]
  exact memLp_finsetSum _ (fun i _ =>
    (pending_memLp s).comp_measurePreserving (measurePreserving_eval _ i))

theorem clockCount_mean (m : ℕ) (hs : s ∈ Icc 0 1) :
    (∫ t, (clockCount m s t : ℝ) ∂clocksLaw m) = m * s := by
  have he (i : Fin m) : (∫ t, pending s (t i) ∂clocksLaw m) = s := by
    have hp := measurePreserving_eval (fun _ : Fin m => uniform) i
    have hm : Measurable (pending s) := measurable_one.indicator measurableSet_Ioi
    apply Eq.trans _ (pending_mean hs)
    rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
  have hi (i : Fin m) : Integrable (fun t => pending s (t i)) (clocksLaw m) :=
    (measurePreserving_eval _ i).integrable_comp_of_integrable
      ((pending_memLp s).integrable (by norm_num))
  simp_rw [clockCount_eq_sum]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp [he]

/-- ps/limits.tex. The count of pending labels is a sum of independent
indicators. The clocks are sampled for the entire game, even after stopping. -/
theorem clockCount_variance (m : ℕ) (hs : s ∈ Icc 0 1) :
    (∫ t, ((clockCount m s t : ℝ) - m * s)^2 ∂clocksLaw m) = m * (s * (1-s)) := by
  have hv := variance_sum_pi (μ:=fun _ : Fin m => uniform)
    (X:=fun _ => pending s) (fun _ => pending_memLp s)
  have he : (∑ i : Fin m, fun t : Fin m → ℝ => pending s (t i)) =
      (fun t => (clockCount m s t : ℝ)) := by
    ext t
    simp [Finset.sum_apply, clockCount_eq_sum]
  rw [he, variance_eq_integral (clockCount_memLp m s).aemeasurable,
    clockCount_mean m hs] at hv
  simpa [pending_variance hs,clocksLaw] using hv

theorem clockCount_deviation (m : ℕ) (hs : s ∈ Icc 0 1) :
    (∫ t, |(clockCount m s t : ℝ) - m * s| ∂clocksLaw m) ≤ √(m * (s * (1-s))) := by
  have hp : MemLp (fun t => |(clockCount m s t : ℝ) - m * s|) 2 (clocksLaw m) :=
    ((clockCount_memLp m s).sub (memLp_const (m * s))).abs
  have hv := variance_nonneg (X:=fun t => |(clockCount m s t : ℝ) - m * s|)
    (μ:=clocksLaw m)
  rw [variance_eq_sub hp] at hv
  simp only [Pi.pow_apply, sq_abs, clockCount_variance m hs] at hv
  exact le_sqrt_of_sq_le (sub_nonneg.mp hv)

theorem clockCount_fraction (m : ℕ) (hm : 1 ≤ m) (hs : s ∈ Icc 0 1) :
    (∫ t, |(clockCount m s t : ℝ)/m - s| ∂clocksLaw m) ≤ 1 / √m := by
  have hm' : (0:ℝ) < m := by positivity
  have he (t : Fin m → ℝ) :
      |(clockCount m s t : ℝ)/m - s| = |(clockCount m s t : ℝ) - m*s| / m := by
    rw [show (clockCount m s t : ℝ)/m - s = ((clockCount m s t : ℝ)-m*s)/m by
      field_simp, abs_div, abs_of_pos hm']
  simp_rw [he, integral_div]
  have hs' : s * (1-s) ≤ 1 := by nlinarith [sq_nonneg (s-1/2)]
  calc
    _ ≤ √(m * (s * (1-s))) / m := by gcongr; exact clockCount_deviation m hs
    _ ≤ √m / m := by gcongr; exact mul_le_of_le_one_right hm'.le hs'
    _ = _ := by
      rw [div_eq_div_iff hm'.ne' (sqrt_pos_of_pos hm').ne', one_mul, ← sq, sq_sqrt hm'.le]

theorem clockCount_fraction_integrable (m : ℕ) (s : ℝ) :
    Integrable (fun t => |(clockCount m s t : ℝ)/m - s|) (clocksLaw m) :=
  ((((clockCount_memLp m s).integrable (by norm_num)).div_const (m:ℝ)).sub
    (integrable_const s)).abs

theorem exp_sub_le {x y : ℝ} (hx : x ≤ 0) : exp x - exp y ≤ |x-y| := by
  by_cases hy : y ≤ x
  · rw [abs_of_nonneg (sub_nonneg.mpr hy)]
    have he := mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (exp_pos x).le
    rw [← exp_add, add_sub_cancel] at he
    nlinarith [mul_le_of_le_one_left (sub_nonneg.mpr hy) (exp_le_one_iff.mpr hx)]
  · exact (sub_nonpos.mpr (exp_le_exp.mpr (le_of_not_ge hy))).trans (abs_nonneg _)

/-- The probability of seeing no further mark is Lipschitz in the proportion
of pending slots. The bound also holds when the stream has rate zero. -/
theorem no_success_le {γ : ℝ} (hγ : 0 ≤ γ) (hs : 0 ≤ s) (N m : ℕ) :
    |exp (-(N:ℝ)*γ/m) - exp (-s*γ)| ≤ γ * |(N:ℝ)/m - s| := by
  have hx : -(N:ℝ)*γ/m ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by simp) hγ) (by positivity)
  have hy : -s*γ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hγ
  have he : |-(N:ℝ)*γ/m - -s*γ| = γ * |(N:ℝ)/m - s| := by
    rw [show -(N:ℝ)*γ/m - -s*γ = -(γ * ((N:ℝ)/m-s)) by ring, abs_neg, abs_mul,
      abs_of_nonneg hγ]
  rw [← he]
  exact abs_sub_le_iff.mpr ⟨exp_sub_le hx, (exp_sub_le hy).trans_eq (abs_sub_comm _ _)⟩

/-- Last part of Lemma lem:slots in ps/limits.tex, for the no-success term alone. -/
theorem no_success_mean {γ : ℝ} (hγ : 0 ≤ γ) (hs : s ∈ Icc 0 1) (m : ℕ) (hm : 1 ≤ m) :
    (∫ t, |exp (-(clockCount m s t : ℝ)*γ/m) - exp (-s*γ)| ∂clocksLaw m) ≤ γ / √m := by
  have hi := (clockCount_fraction_integrable m s).const_mul γ
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) hi
    (.of_forall fun _ => no_success_le hγ hs.1 _ _)).trans ?_
  rw [integral_const_mul, ← mul_one_div]
  exact mul_le_mul_of_nonneg_left (clockCount_fraction m hm hs) hγ

end Sharp.PS.Slots
