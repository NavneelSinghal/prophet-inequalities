module

public import ProphetSecretary.Proofs.Fixed.LossAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical
namespace Sharp.Fixed.Loss


/-! After rejection (fix.tex:891–905) the duration difference is at
most 1 − min(h(y), z), and always at most 1 − r(y). -/

attribute [local instance] uniform_prob
variable {F : Reduction} {i : ℕ} {x y s z H : ℝ}

def after (F : Reduction) (H y z : ℝ) :=
  if F.a < z then pos (H-y) * (pos (1/2-F.plan.h y) + pos (1/2-z)) else 0

theorem after_bound (h : F.base) (hr : Regular F) (hp : Shape F) (i : ℕ)
    (hyx : y ≤ x) (hx : x ≤ H) (hs : s ∈ unit) (hsz : s < z) :
    error F i x y (z,1-s) ≤ after F H y z := by
  unfold after
  split
  next hz =>
    let b := pos (1/2-F.plan.h y) + pos (1/2-z)
    let w := W F (z,1-s)
    have h0 : 0 ≤ b := add_nonneg (le_max_right _ _) (le_max_right _ _)
    have hΔ : duration F (z,1-s) x - duration F (z,1-s) y - 1/2 ≤ b := by
      have hh := (duration_lower hp hs z y).2
      have hu := duration_le hr hs z x
      have h' : 1/2 - min (F.plan.h y) z ≤ b := by
        unfold b pos
        rcases le_total (F.plan.h y) z with hle | hge
        · rw [min_eq_left hle]
          exact le_add_of_le_of_nonneg (le_max_left _ _) (le_max_right _ _)
        · rw [min_eq_right hge]
          exact le_add_of_nonneg_of_le (le_max_right _ _) (le_max_left _ _)
      linarith
    have hu : pos (x-w) - pos (y-w) ≤ pos (H-y) := by
      unfold pos
      apply le_trans _ (le_max_left _ _)
      rw [sub_le_iff_le_add]
      exact max_le (by linarith [le_max_left (y-w) (0:ℝ)])
        (add_nonneg (sub_nonneg.mpr (hyx.trans hx)) (le_max_right _ _))
    have hu0 : 0 ≤ pos (x-w) - pos (y-w) :=
      sub_nonneg.mpr (max_le_max (sub_le_sub hyx le_rfl) le_rfl)
    rw [mul_comm (pos (H-y))]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hΔ hu hu0 h0)
      (weight_mem h hr i _).1).trans
        (mul_le_of_le_one_left (mul_nonneg h0 (le_max_right _ _)) (weight_mem h hr i _).2)
  next hz =>
    have hh : ¬1-s ≤ F.plan.stop z := by
      change ¬F.plan.α < z at hz
      rw [Schedule.stop,ite_eq_left (le_of_not_gt hz)]
      linarith
    simp [error, weight, live, ind, hh]

theorem after_int (F : Reduction) (H y : ℝ) : Integrable (after F H y) uniform := by
  have hc : Continuous (fun z => pos (H-y)*(pos (1/2-F.plan.h y)+pos (1/2-z))) := by
    unfold pos; fun_prop
  exact hc.integrableOn_Ioc.indicator measurableSet_Ioi

private theorem after_extra (a : ℝ) :
    (∫ z in a..1, z * pos (1/2-z)) ≤ pos (1/2-a)^2/4 := by
  have hhi (b : ℝ) (hb : 1/2 ≤ b) : (∫ z in b..1, z * pos (1/2-z)) = 0 := by
    have hh : EqOn (fun z => z * pos (1/2-z)) (fun _ => 0) (uIcc b 1) := by
      intro z hz
      have hz' : 1/2 ≤ z := (le_min hb (by norm_num)).trans hz.1
      simp only [pos,max_eq_right (sub_nonpos.mpr hz'),mul_zero]
    rw [intervalIntegral.integral_congr hh]
    simp
  rcases le_total (1/2:ℝ) a with hle | hge
  · rw [hhi a hle]
    positivity
  have hc : Continuous (fun z : ℝ => z * pos (1/2-z)) := by unfold pos; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable a (1/2)) (hc.intervalIntegrable _ _),hhi _ le_rfl, add_zero]
  have hb : Continuous (fun z : ℝ => 1/2*(1/2-z)) := by fun_prop
  refine (intervalIntegral.integral_mono_on hge (hc.intervalIntegrable _ _) (hb.intervalIntegrable _ _)
    (fun z hz => ?_)).trans ?_
  · rw [pos,max_eq_left (sub_nonneg.mpr hz.2)]
    exact mul_le_mul_of_nonneg_right hz.2 (sub_nonneg.mpr hz.2)
  · rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (g := fun z : ℝ => z) intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_const,integral_id,pos,max_eq_left (sub_nonneg.mpr hge)]
    simp only [smul_eq_mul]; exact le_of_eq (by ring)

theorem after_mean (h : F.base) (H y : ℝ) :
    (∫ a, lower (after F H y) a ∂timeLaw) ≤
      pos (H-y)*((1-F.a^2)/2*pos (1/2-F.plan.h y) + pos (1/2-F.a)^2/4) := by
  rw [lower_mean (after_int F H y)]
  let d := pos (1/2-F.plan.h y)
  have he (z : ℝ) : z * after F H y z = (Ioi F.a).indicator
      (fun z => pos (H-y) * (z*d + z*pos (1/2-z))) z := by
    by_cases hz : F.a < z <;> simp [after,hz,d,mul_add,mul_left_comm z]
  simp_rw [he]
  have ha := h.2.2.2.2.2.2.2.1
  have hc : Continuous (fun z : ℝ => z * pos (1/2-z)) := by unfold pos; fun_prop
  rw [integral_indicator measurableSet_Ioi, uniform, Measure.restrict_restrict measurableSet_Ioi,
    inter_comm, Ioc_inter_Ioi, max_eq_right ha.1.le,← intervalIntegral.integral_of_le ha.2.le,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const,integral_id,one_pow]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (after_extra F.a))
    (le_max_right _ _)


theorem estimate (h : F.base) (hr : Regular F) (hp : Shape F) (i : ℕ) (H : ℝ) :
    PairEstimate F i H := by
  intro x hx y _ hyx
  unfold Schedule.pair
  split
  next hy =>
    apply integral_nonpos_of_ae
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae uniform_mem] with a ha
    apply error_nonpos h hr i hyx
    have hu := duration_le hr (one_sub_mem ha) a.1 x
    have hv := (duration_lower hp (one_sub_mem ha) a.1 y).1
    rw [sub_sub_cancel] at hu hv
    exact show duration F (a.1,a.2) x - duration F (a.1,a.2) y ≤ 1/2 by linarith
  obtain ⟨C,hC,hb⟩ := before_bound h hr hp i hyx
  have hb' := upper_int (before_int hp x C)
  have ha' := lower_int (after_int F H y)
  apply le_trans _ (add_le_add (before_mean h hp x hC) (after_mean h H y))
  rw [← integral_add hb' ha']
  refine integral_mono_ae (error_int h hr i x y) (hb'.add ha') ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae uniform_mem,
    Measure.quasiMeasurePreserving_snd.ae uniform_mem, off_diagonal] with a hz ht he
  rcases lt_or_gt_of_ne he with hlt | hgt
  · have hh := hb a.1 hz (1-a.2) (one_sub_mem ht) hlt
    rw [sub_sub_cancel] at hh
    simpa [upper,lower,ind,hlt,hlt.not_gt] using hh
  · have hh := after_bound h hr hp i hyx hx.2 (one_sub_mem ht) hgt
    rw [sub_sub_cancel] at hh
    simpa [upper,lower,ind,hgt,hgt.not_gt] using hh

/-- The probability and integration arguments do not require any
further properties of the schedule beyond regularity and its shape. -/
theorem log_of_shape (h : F.base) (hr : Regular F) (hp : Shape F) (hi : i ∈ F.labels)
    (hb : F.bounded (F.G*H)) :
    F.loss i / (F.G * F.E.pᵢ i * F.E.kᵢ i) ≤
      ∫ x, F.plan.L F.l (F.E.kᵢ i) x + F.plan.pair F.l H x ∂F.logDraw i :=
  log_of_estimate h hr hi hb (estimate h hr hp i H)

end Sharp.Fixed.Loss
