module

public import ProphetSecretary.Proofs.Prices.EarlyMean
public import ProphetSecretary.Proofs.Prices.AreaBounds
public import ProphetSecretary.Proofs.Prices.Loss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integrating the probability that the distinguished label is pending
and the loss of accepting an ordinary offer, ran.tex 1087–1137. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Early

variable {E : Normal} {y : ℝ}

private theorem time_eq (u : Data) (p q y : ℝ) :
    (∫ s in (0:ℝ)..1, s * weight u p q s y) =
      ∫ s in (0:ℝ)..min 1 (2 * pos (y-u.db)), s * (p + q * pos (u.b+s/2-y)) := by
  let l := 2 * pos (y-u.db)
  have hl : 0 ≤ l := mul_nonneg (by norm_num) (le_max_right _ _)
  let f (s : ℝ) := s * (p + q * pos (u.b+s/2-y))
  rw [intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (le_min zero_le_one hl)]
  trans ∫ s in Ioc (0:ℝ) 1, (Iio l).indicator f s
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have he : u.db+s/2 < y ↔ s < l := by
      unfold l pos
      rcases le_total (y-u.db) 0 with h|h
      · rw [max_eq_right h]
        constructor <;> intro ha <;> linarith [hs.1]
      · rw [max_eq_left h]; constructor <;> intro ha <;> linarith
    simp [weight,he,indicator,f,mul_ite]
  rw [integral_indicator measurableSet_Iio,setIntegral_congr_set Iio_ae_eq_Iic,
    Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioc_inter_Iic]

private theorem count_eq (u : Data) (y : ℝ) :
    (∫ s in (0:ℝ)..1, s * weight u 1 0 s y) = (min 1 (2 * pos (y-u.db)))^2 / 2 := by
  rw [time_eq]
  simp [integral_id]

theorem count_high (_h : E.valid) (_hb : E.d < top E) (y : ℝ) :
    let u := data E
    (∫ s in (0:ℝ)..1, s * weight u 1 0 s y) ≤ 1/2 := by
  dsimp only
  rw [count_eq]
  have hl : 0 ≤ 2 * pos (y-(data E).db) := mul_nonneg (by norm_num) (le_max_right _ _)
  exact div_le_div_of_nonneg_right ((pow_le_pow_left₀ (le_min zero_le_one hl)
    (min_le_left _ _) 2).trans_eq (one_pow _)) (by norm_num)

theorem count_low (h : E.valid) (hb : E.d < top E) (hy : y ≤ top E) :
    let u := data E
    (∫ s in (0:ℝ)..1, s * weight u 1 0 s y) ≤ min (1/2) (2*(u.b-u.db)^2) := by
  refine le_min (count_high h hb y) ?_
  rw [count_eq]
  have hl : 0 ≤ 2 * pos (y-(data E).db) := mul_nonneg (by norm_num) (le_max_right _ _)
  have hu : min 1 (2 * pos (y-(data E).db)) ≤ 2 * ((data E).b-(data E).db) :=
    (min_le_right _ _).trans (mul_le_mul_of_nonneg_left
      (max_le (sub_le_sub hy le_rfl) (sub_nonneg.mpr (db_le h hb))) (by norm_num))
  linarith only [pow_le_pow_left₀ (le_min zero_le_one hl) hu 2]

private theorem loss_bound (u : Data) (y v : ℝ) (hv : min 1 (2 * pos (y-u.db)) ≤ v) :
    (∫ s in (0:ℝ)..1, s * weight u 0 1 s y) ≤
      ∫ s in (0:ℝ)..v, s * pos (u.b+s/2-y) := by
  have hl : 0 ≤ 2 * pos (y-u.db) := mul_nonneg (by norm_num) (le_max_right _ _)
  rw [time_eq]
  simp only [one_mul,zero_add]
  refine intervalIntegral.integral_mono_interval le_rfl (le_min zero_le_one hl) hv ?_
    (Continuous.intervalIntegrable (by unfold pos; fun_prop) _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact mul_nonneg hs.1.le (le_max_right _ _)

private theorem loss_eval {a b d : ℝ} (ha : a ≤ b) (hd : 0 ≤ d+a/2) :
    (∫ s in a..b, s * pos (d+s/2)) = (b^2-a^2)/2*d + (b^3-a^3)/6 := by
  trans ∫ s in a..b, s * d + s^2 / 2
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le ha]
    intro s hs
    dsimp only
    rw [pos,max_eq_left (show 0 ≤ d+s/2 by linarith only [hs.1,hd])]
    ring
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),intervalIntegral.integral_mul_const,
    integral_id,intervalIntegral.integral_div,integral_pow]
  norm_num
  ring

private theorem chord {b d m : ℝ} (hb : d < b) (hm : m ∈ Icc d b)
    (hy : y ∈ Icc d b) :
    (2 * pos (y-m))^2 / 2 * (b-y) + (2 * pos (y-m))^3 / 6 ≤
      4*(b-m)^3/3 * ((y-d)/(b-d)) := by
  rw [← mul_div_assoc,le_div_iff₀ (sub_pos.mpr hb)]
  rcases le_total y m with he|he
  · rw [pos,max_eq_right (sub_nonpos.mpr he)]
    simp only [mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,zero_mul,
      zero_pow (by decide : (3:ℕ) ≠ 0),add_zero]
    exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num)
      (pow_nonneg (sub_nonneg.mpr hm.2) _)) (by norm_num)) (sub_nonneg.mpr hy.1)
  rw [pos,max_eq_left (sub_nonneg.mpr he)]
  have h₁ : 2*(y-m)^2*((b-m)-(y-m)/3) ≤ 4*(b-m)^2/3*(y-m) := by
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hy.2))
      (show 0 ≤ 2*(b-m)-(y-m) by linarith only [hy.2,hm.2])]
  have h₂ : (y-m)*(b-d) ≤ (b-m)*(y-d) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hm.1) (sub_nonneg.mpr hy.2)]
  linarith only [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hb.le),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg (b-m))]

theorem loss_low (h : E.valid) (hb : E.d < top E) (hy : y ∈ Icc E.d (top E)) :
    let u := data E
    (∫ s in (0:ℝ)..1, s * weight u 0 1 s y) ≤
      4*(u.b-u.db)^3/3 * ((y-u.d)/(u.b-u.d)) := by
  let u := data E
  let t := 2 * pos (y-u.db)
  refine (loss_bound u y t (min_le_right _ _)).trans ?_
  have ht : 0 ≤ t := mul_nonneg (by norm_num) (le_max_right _ _)
  have he (s : ℝ) : u.b + s/2 - y = u.b - y + s/2 := by ring
  simp_rw [he]
  rw [loss_eval ht (show 0 ≤ u.b-y+0/2 by simpa using (show y ≤ u.b from hy.2)),zero_pow (by decide : (2:ℕ) ≠ 0),
    zero_pow (by decide : (3:ℕ) ≠ 0),sub_zero,sub_zero]
  exact chord hb ⟨db_ge h hb,db_le h hb⟩ hy

private theorem high_eval {e : ℝ} (he : 0 ≤ e) :
    (∫ s in (0:ℝ)..1, s * pos (-e+s/2)) = Data.tailLoss e := by
  have hz {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 2*e) :
      (∫ s in (0:ℝ)..t, s * pos (-e+s/2)) = 0 := by
    have hh : EqOn (fun s => s * pos (-e+s/2)) (fun _ => 0) (uIcc 0 t) := by
      rw [uIcc_of_le ht]
      intro s hs
      dsimp only
      rw [pos,max_eq_right (show -e+s/2 ≤ 0 by linarith only [ht',hs.2]),mul_zero]
    rw [intervalIntegral.integral_congr hh]
    simp
  rcases le_total (1/2) e with h|h
  · exact (hz zero_le_one (by linarith)).trans (Data.tailLoss_right h).symm
  have hi (a b : ℝ) : IntervalIntegrable (fun s => s * pos (-e+s/2)) volume a b :=
    Continuous.intervalIntegrable (by unfold pos; fun_prop) _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (2*e)) (hi _ 1),
    hz (by linarith) le_rfl,loss_eval (by linarith) (by linarith),Data.tailLoss_left h]
  ring

private theorem high_max {u : Data} (hz : 0 < 1-u.z) {e : ℝ} (he : e ∈ Icc 0 (u.V-u.b)) :
    Data.tailLoss e ≤ (1-u.z) * (max (u.loss 0) (u.loss (u.V-u.b)) - u.g*e) := by
  rw [mul_comm,← div_le_iff₀ hz,le_sub_iff_add_le']
  change u.loss e ≤ _
  let a := u.V-u.b
  rcases (he.1.trans he.2).eq_or_lt with h|ha
  · rw [le_antisymm (he.2.trans h.ge) he.1]
    exact le_max_left _ _
  have hl : a*(u.loss e-u.loss 0) ≤ e*(u.loss a-u.loss 0) := by
    change a*(u.g*e+Data.tailLoss e/(1-u.z)-(u.g*0+Data.tailLoss 0/(1-u.z))) ≤
      e*(u.g*a+Data.tailLoss a/(1-u.z)-(u.g*0+Data.tailLoss 0/(1-u.z)))
    simp only [div_eq_mul_inv]
    linarith only [mul_le_mul_of_nonneg_right (Data.tailLoss_secant he.1 he.2) (inv_nonneg.mpr hz.le)]
  rcases le_total (u.loss a) (u.loss 0) with h|h
  · refine le_trans ?_ (le_max_left _ _)
    apply le_of_mul_le_mul_left _ ha
    linarith only [hl,mul_le_mul_of_nonneg_left h he.1]
  refine le_trans ?_ (le_max_right _ _)
  apply le_of_mul_le_mul_left _ ha
  linarith only [hl,mul_nonneg (sub_nonneg.mpr he.2) (sub_nonneg.mpr h)]

theorem loss_high (h : E.valid) (hb : E.d < top E) (hy : y ∈ Icc (top E) E.G.V) :
    let u := data E
    (∫ s in (0:ℝ)..1, s * weight u 0 1 s y) ≤
      (1-u.z) * (max (u.loss 0) (u.loss (u.V-u.b)) - c*(y-u.b)) := by
  let u := data E
  have hz : 0 < 1-u.z := by
    have := Game.sample_prob (Area.obound h)
    rw [Area.z_eq h,sub_sub_cancel]
    refine (Area.q_range h).1.trans_le (measureReal_mono ?_)
    exact fun _ hx => (show _ = (0:ℝ) from hx).le.trans ((Area.d_pos h).trans hb).le
  have he : y-u.b ∈ Icc 0 (u.V-u.b) := ⟨sub_nonneg.mpr hy.1,sub_le_sub hy.2 le_rfl⟩
  refine (loss_bound u y 1 (min_le_left _ _)).trans ?_
  have heq (s : ℝ) : u.b + s/2 - y = -(y-u.b)+s/2 := by ring
  simp_rw [heq]
  rw [high_eval he.1]
  exact high_max hz he

end Sharp.Prices.Early
