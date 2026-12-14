module

public import ProphetSecretary.Proofs.Games.MomentVariancePair
public import ProphetSecretary.Proofs.Games.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Sharp.Cloud Topology
namespace Sharp.PS.Moment
open Game
variable {G : Game} {E : Normal} {B h u v : ℝ} {μ : Law}

/-! During a decision the new shortfall is that of max(x,v), where
v is the continuation after rejection and x is the mark. Its squared
change dominates the conditional variance over the fresh label draw. -/

def changeB (h u v x : ℝ) := pos (h-u) - pos (h-max x v)
def potential (h v : ℝ) := pos (h-v)^2 - h^2

theorem changeB_bound (hh : 0 ≤ h) (hu : 0 ≤ u) (hv : 0 ≤ v) (x : ℝ) :
    |changeB h u v x| ≤ h := by
  have hp (a : ℝ) (ha : 0 ≤ a) : pos (h-a) ∈ Icc 0 h :=
    ⟨le_max_right _ _,max_le (sub_le_self _ ha) hh⟩
  have ha := hp u hu
  have hb := hp (max x v) (hv.trans (le_max_right _ _))
  rw [changeB,abs_le]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

theorem drop_eq (h v x : ℝ) : drop h v x = changeB h v v x := by
  unfold drop changeB pos
  rcases le_total x v with hx|hx
  · rw [max_eq_right hx,sub_self,max_eq_right (sub_nonpos.mpr ((min_le_left x h).trans hx))]
  rw [max_eq_left hx]
  rcases le_total x h with he|he
  · rw [min_eq_left he,max_eq_left (sub_nonneg.mpr hx),
      max_eq_left (sub_nonneg.mpr (hx.trans he)),max_eq_left (sub_nonneg.mpr he)]
    ring
  rw [min_eq_right he,max_eq_right (sub_nonpos.mpr he),sub_zero]

theorem jump_le [IsProbabilityMeasure μ] (hh : 0 ≤ h) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    labelJump μ h v ≤ ∫ x, changeB h u v x ^ 2 ∂μ := by
  have he (x y : ℝ) : drop h v x - drop h v y = changeB h u v x - changeB h u v y := by
    rw [drop_eq,drop_eq]
    unfold changeB
    ring
  have hm : Measurable (changeB h u v) := by unfold changeB pos; fun_prop
  unfold labelJump
  simp_rw [he]
  rw [pair_square hm (.of_forall (changeB_bound hh hu hv))]
  exact sub_le_self _ (sq_nonneg _)

theorem saved_mem (hh : 0 ≤ h) {x : ℝ} (hx : 0 ≤ x) : saved h x ∈ Icc 0 (h^2) :=
  ⟨sub_nonneg.mpr (pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ hx) hh) _),
    sub_le_self _ (sq_nonneg _)⟩

theorem mark_ineq (hh : 0 ≤ h) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (u v : ℝ) :
    -2 * pos (h-u) * (pos (x-v) + (v-u)) + potential h u +
        changeB h u v x ^ 2 + min 1 ((n:ℝ) * pos (x-v)) * saved h x ≤
      if x ≤ v then potential h v else 0 := by
  have he : pos (h-u) * changeB h u v x ≤ pos (h-u) * (pos (x-v) + (v-u)) := by
    unfold changeB
    rcases le_total h u with hle|hle
    · simp [pos,max_eq_right (sub_nonpos.mpr hle)]
    apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
    have hm : pos (x-v) + v = max x v := by rw [pos,← max_add_add_right,sub_add_cancel,zero_add]
    rw [pos,max_eq_left (sub_nonneg.mpr hle),← add_sub_assoc,hm]
    linarith only [show h-max x v ≤ pos (h-max x v) from le_max_left _ _]
  have hid : potential h (max x v) = potential h u +
      changeB h u v x ^ 2 - 2*pos (h-u)*changeB h u v x := by
    unfold potential changeB
    ring
  have hl : potential h (max x v) + min 1 ((n:ℝ) * pos (x-v)) * saved h x ≤
      if x ≤ v then potential h v else 0 := by
    split
    next hle => simp [max_eq_right hle,pos,max_eq_right (sub_nonpos.mpr hle)]
    next hle =>
      rw [max_eq_left (le_of_not_ge hle)]
      have hs := mul_le_of_le_one_left (saved_mem hh hx).1
        (min_le_left 1 ((n:ℝ) * pos (x-v)))
      unfold potential
      unfold saved at hs ⊢
      linarith only [hs]
  linarith only [he,hid,hl]

theorem mark_rate [IsFiniteMeasure μ] (hm : Integrable id μ)
    (hx : ∀ᵐ x ∂μ, 0 ≤ x) (hh : 0 ≤ h) (hu : 0 ≤ u) (hv : 0 ≤ v)
    {J : ℝ} (hj : J ≤ ∫ x, changeB h u v x ^ 2 ∂μ) (n : ℕ) :
    -2 * pos (h-u) * (Flow.gain μ v + μ.real univ * (v-u)) +
        μ.real univ * potential h u + (J + ramp μ h n v) ≤
      ∫ x, if x ≤ v then potential h v else 0 ∂μ := by
  have hc : Integrable (fun x => changeB h u v x ^ 2) μ := by
    apply Integrable.of_bound (C:=h^2) (by unfold changeB pos; fun_prop)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (changeB_bound hh hu hv _) _
  have hr : Integrable (fun x => min 1 ((n:ℝ) * pos (x-v)) * saved h x) μ := by
    apply Integrable.of_bound (C:=h^2) (by unfold saved pos; fun_prop)
    filter_upwards [hx] with x hx
    have hs := saved_mem hh hx
    rw [Real.norm_of_nonneg (mul_nonneg (le_min zero_le_one
      (mul_nonneg (Nat.cast_nonneg n) (show 0 ≤ pos (x-v) from le_max_right _ _))) hs.1)]
    exact (mul_le_of_le_one_left hs.1 (min_le_left _ _)).trans hs.2
  have hi : Integrable (fun x => pos (x-v)) μ :=
    (hm.sub (integrable_const v)).sup (integrable_const 0)
  have he : Integrable (fun x => if x ≤ v then potential h v else 0) μ :=
    (integrable_const _).indicator measurableSet_Iic
  have hb := hi.add (integrable_const (v-u))
  have hd := (hb.const_mul (-2*pos (h-u))).add (integrable_const (potential h u))
  have hf := hd.add hc
  simp only [Pi.add_def] at hb hd hf
  have ht := integral_mono_ae (hf.add hr) he
    (hx.mono fun x hx => mark_ineq hh n hx u v)
  simp only [Pi.add_apply,integral_add hf hr,integral_add hd hc,
    integral_add (hb.const_mul _) (integrable_const _),integral_const_mul,
    integral_add hi (integrable_const _),integral_const,smul_eq_mul] at ht
  unfold Flow.gain ramp
  linarith only [hj,ht]

end Sharp.PS.Moment
