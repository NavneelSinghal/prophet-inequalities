module

public import ProphetSecretary.Proofs.Windows.StripChordProfile
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Pairing symmetric points on the reciprocal chord converts its mean to
a geometric integral. Its even moments satisfy the same backward recurrence
as the upper bounds in tools/window_envelope.py. -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace Sharp.Windows.StripChord
variable {u v x y z t : ℝ}

def ratio (u v : ℝ) := ((u-v)/(u+v))^2

theorem ratio_mem (hu : 0 < u) (hv : 0 < v) : ratio u v ∈ Ico (0:ℝ) 1 := by
  refine ⟨sq_nonneg _,?_⟩
  rw [ratio,div_pow,div_lt_iff₀ (sq_pos_of_pos (add_pos hu hv))]
  linarith only [mul_pos hu hv]

def moment (z : ℝ) (j : ℕ) := ∫ t in (0:ℝ)..1, t^(2*j) / (1-z*t^2)

theorem denom (hz : z ∈ Ico (0:ℝ) 1) (ht : t ∈ unit) :
    1-z ≤ 1-z*t^2 :=
  sub_le_sub_left (mul_le_of_le_one_right hz.1 (pow_le_one₀ ht.1 ht.2)) _

theorem denom_pos (hz : z ∈ Ico (0:ℝ) 1) (ht : t ∈ unit) : 0 < 1-z*t^2 :=
  (sub_pos.mpr hz.2).trans_le (denom hz ht)

theorem moment_int (hz : z ∈ Ico (0:ℝ) 1) (j : ℕ) :
    IntervalIntegrable (fun t => t^(2*j) / (1-z*t^2)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact (continuousOn_id.pow _).div (continuousOn_const.sub
    (continuousOn_const.mul (continuousOn_id.pow _))) fun _ ht => (denom_pos hz ht).ne'

theorem moment_nonneg (hz : z ∈ Ico (0:ℝ) 1) (j : ℕ) : 0 ≤ moment z j :=
  intervalIntegral.integral_nonneg zero_le_one fun _ ht =>
    div_nonneg (pow_nonneg ht.1 _) (denom_pos hz ht).le

theorem moment_succ (hz : z ∈ Ico (0:ℝ) 1) (j : ℕ) :
    moment z j = 1/(2*(j:ℝ)+1) + z * moment z (j+1) := by
  have he : (∫ t in (0:ℝ)..1, t^(2*j)) = 1/(2*(j:ℝ)+1) := by
    rw [integral_pow]; simp
  have hi : IntervalIntegrable (fun t : ℝ => t^(2*j)) volume 0 1 :=
    (continuous_id'.pow _).intervalIntegrable _ _
  rw [← he,moment,moment,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hi
      ((moment_int hz _).const_mul z)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  have hp := denom_pos hz ht
  dsimp only
  rw [Nat.mul_add,Nat.mul_one,pow_add]
  field_simp
  ring

theorem moment_top (hz : z ∈ Ico (0:ℝ) 1) (j : ℕ) :
    moment z j ≤ 1/((2*(j:ℝ)+1)*(1-z)) := by
  calc
    _ ≤ ∫ t in (0:ℝ)..1, t^(2*j) / (1-z) :=
      intervalIntegral.integral_mono_on zero_le_one (moment_int hz _)
        (((continuous_id'.pow _).div_const _).intervalIntegrable _ _)
          fun t ht => div_le_div_of_nonneg_left (pow_nonneg ht.1 _) (sub_pos.mpr hz.2)
            (denom hz ht)
    _ = _ := by
      rw [intervalIntegral.integral_div,integral_pow]
      simp [div_eq_mul_inv,mul_comm]

theorem chord_cont (hu : 0 < u) (hv : 0 < v) : ContinuousOn (chord u v) unit :=
  continuousOn_const.div (((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
    (continuousOn_id.mul continuousOn_const)) fun _ h => (den_pos hu hv h).ne'

private theorem pair (hu : 0 < u) (hv : 0 < v) (ht : t ∈ unit) :
    chord u v ((-1/2)*t+1/2) + chord u v ((1/2)*t+1/2) =
      (4*u*v/(u+v)) * (t^(2*(0:ℕ))/(1-ratio u v*t^2)) := by
  have hm : (-1/2)*t+1/2 ∈ unit := by
    constructor <;> linarith only [ht.1,ht.2]
  have hp : (1/2)*t+1/2 ∈ unit := by
    constructor <;> linarith only [ht.1,ht.2]
  have hd := denom_pos (ratio_mem hu hv) ht
  have h₁ := den_pos hu hv hm
  have h₂ := den_pos hu hv hp
  have h₃ := add_pos hu hv
  unfold chord
  rw [Nat.mul_zero,pow_zero]
  rw [div_add_div _ _ h₁.ne' h₂.ne', div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero h₁.ne' h₂.ne') (mul_ne_zero h₃.ne' hd.ne')]
  unfold ratio
  field_simp
  ring

theorem mean_eq (hu : 0 < u) (hv : 0 < v) :
    (∫ t in (0:ℝ)..1, chord u v t) = 2*u*v/(u+v) * moment (ratio u v) 0 := by
  let f := chord u v
  have hf : ContinuousOn f unit := chord_cont hu hv
  have hi {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
      IntervalIntegrable f volume a b :=
    (hf.mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable
  have hi' {c : ℝ} (hc : ∀ t ∈ unit, c*t+1/2 ∈ unit) :
      IntervalIntegrable (fun t => f (c*t+1/2)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact hf.comp ((continuousOn_const.mul continuousOn_id).add continuousOn_const) hc
  have he : (∫ t in (0:ℝ)..1, f ((-1/2)*t+1/2) + f ((1/2)*t+1/2)) =
      (4*u*v/(u+v)) * moment (ratio u v) 0 := by
    rw [moment,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    exact fun _ ht => pair hu hv ht
  rw [intervalIntegral.integral_add
    (hi' (by intro t ht; constructor <;> linarith only [ht.1,ht.2]))
    (hi' (by intro t ht; constructor <;> linarith only [ht.1,ht.2])),
    intervalIntegral.integral_comp_mul_add f (by norm_num : (-1/2:ℝ) ≠ 0),
    intervalIntegral.integral_comp_mul_add f (by norm_num : (1/2:ℝ) ≠ 0)] at he
  norm_num [smul_eq_mul] at he
  have hj := intervalIntegral.integral_add_adjacent_intervals
    (hi (a := 0) (b := 1/2) le_rfl (by norm_num) (by norm_num))
    (hi (by norm_num) (le_refl 1) (by norm_num))
  rw [intervalIntegral.integral_symm (b := (1/2:ℝ)) (a := 0)] at he
  change (∫ t in (0:ℝ)..1, f t) = _
  rw [show 4*u*v/(u+v) * moment (ratio u v) 0 =
      2 * (2*u*v/(u+v) * moment (ratio u v) 0) by ring] at he
  linarith only [he,hj]

theorem area_le {n : ℕ} {A : System n} (ha : A.base) (hx : x ∈ unit) (hy : y ∈ unit)
    (hxy : x ≤ y) (hu : A.F x ≤ u) (hv : A.F y ≤ v) :
    (∫ t in x..y, A.F t) ≤ (y-x)*(2*u*v/(u+v) * moment (ratio u v) 0) := by
  rcases hxy.eq_or_lt with rfl|hxy
  · simp
  have hp := (F_pos ha hx).trans_le hu
  have hq := (F_pos ha hy).trans_le hv
  have hm (t : ℝ) (ht : t ∈ unit) : (y-x)*t+x ∈ unit := by
    rw [show (y-x)*t+x = (1-t)*x+t*y by ring]
    exact (convex_Icc ..) hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hc : ContinuousOn (fun t => A.F ((y-x)*t+x)) unit :=
    (Profile.F_cont ha).comp ((continuousOn_const.mul continuousOn_id).add continuousOn_const) hm
  have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hc.mono (by rw [uIcc_of_le zero_le_one]; exact Subset.rfl)).intervalIntegrable
    ((chord_cont hp hq).mono (by rw [uIcc_of_le zero_le_one]; exact Subset.rfl)).intervalIntegrable
    (fun t ht => by rw [show (y-x)*t+x = (1-t)*x+t*y by ring]; exact chord_upper ha hx hy hu hv ht)
  rw [intervalIntegral.integral_comp_mul_add A.F (sub_pos.mpr hxy).ne',mul_zero,zero_add,mul_one,
    sub_add_cancel,smul_eq_mul,inv_mul_le_iff₀ (sub_pos.mpr hxy),mean_eq hp hq] at h
  exact h

end Sharp.Windows.StripChord
