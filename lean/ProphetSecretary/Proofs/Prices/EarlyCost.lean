module

public import ProphetSecretary.Proofs.Prices.EarlyCostLayer
public import ProphetSecretary.Proofs.Prices.EarlyCostTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two bounds obtained by charging all early offers against
the ordinary intensity, ran.tex 1094–1124. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Early
open Game PS Area
variable {E : Normal} {x y : ℝ}

private theorem time_nonneg (u : Data) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (y : ℝ) :
    0 ≤ ∫ s in (0:ℝ)..1, s * weight u p q s y := by
  apply intervalIntegral.integral_nonneg zero_le_one
  intro s hs
  apply mul_nonneg hs.1
  unfold weight
  split
  · exact add_nonneg hp (mul_nonneg hq (le_max_right _ _))
  · exact le_rfl

private theorem cost_split (h : E.valid) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hl : ∀ y ∈ Icc E.d (top E), (∫ s in (0:ℝ)..1, s * weight (data E) p q s y) ≤ f y)
    (hu : ∀ y ∈ Icc (top E) E.G.V, (∫ s in (0:ℝ)..1, s * weight (data E) p q s y) ≤ g y) :
    cost E.G (weight (data E) p q) ≤ (∫ y in Ioc 0 (top E), f y ∂E.ordinary.intensity) +
      (∫ y in Ioc (top E) E.G.V, g y ∂E.ordinary.intensity) := by
  have := intensity_finite h
  have hi := (integrable_indicator_iff measurableSet_Ioc).mpr
    (int_Ioc E.ordinary.intensity 0 (top E) hf)
  have hj := (integrable_indicator_iff measurableSet_Ioc).mpr
    (int_Ioc E.ordinary.intensity (top E) E.G.V hg)
  rw [← integral_indicator measurableSet_Ioc,← integral_indicator measurableSet_Ioc,
    ← integral_add hi hj]
  refine integral_mono_of_nonneg (.of_forall fun _ => time_nonneg _ hp hq _) (hi.add hj) ?_
  filter_upwards [intensity_range h] with y hy
  rcases le_or_gt y (top E) with he|he
  · rw [indicator_of_mem (show y ∈ Ioc 0 (top E) from ⟨(d_pos h).trans_le hy.1,he⟩),
      indicator_of_notMem (show y ∉ Ioc (top E) E.G.V from fun hh => hh.1.not_ge he),add_zero]
    exact hl y ⟨hy.1,he⟩
  · rw [indicator_of_notMem (show y ∉ Ioc 0 (top E) from fun hh => he.not_ge hh.2),
      indicator_of_mem (show y ∈ Ioc (top E) E.G.V from ⟨he,hy.2⟩),zero_add]
    exact hu y ⟨he.le,hy.2⟩

theorem cost_count (h : E.valid) (hb : E.d < top E) :
    let u := data E
    cost E.G (weight u 1 0) ≤ (u.l-u.lb)*min (1/2) (2*(u.b-u.db)^2)+u.lb/2 := by
  let u := data E
  let k := min (1/2) (2*(u.b-u.db)^2)
  have hh := cost_split h zero_le_one le_rfl (continuous_const (y := k))
    (continuous_const (y := (1:ℝ)/2)) (fun _ hy => count_low h hb hy.2)
    (fun y _ => count_high h hb y)
  rw [setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one_div] at hh
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_right (low_rate h hb)
    (by unfold k; positivity)) (div_le_div_of_nonneg_right (high_rate h hb) zero_le_two))

private theorem high_mass (h : E.valid) :
    (maxLaw E).real (Ioc (top E) E.G.V) = (data E).z := by
  rw [maxLaw_Ioc h (top_le h),F_top h,z_eq h]

private theorem excess_high (h : E.valid) :
    (∫ w, pos (E.O w-top E) ∂E.ordinary.sample) =
      ∫ y in Ioc (top E) E.G.V, y-top E ∂maxLaw E := by
  rw [maxLaw,Normal.O,setIntegral_map (f := fun y => y-top E) measurableSet_Ioc
    (by fun_prop) E.ordinary.measurable_M.aemeasurable,
    ← integral_indicator (E.ordinary.measurable_M measurableSet_Ioc)]
  apply integral_congr_ae
  filter_upwards [O_le h] with z hz
  change pos (E.O z-top E) = (E.O ⁻¹' Ioc (top E) E.G.V).indicator (fun z => E.O z-top E) z
  rcases le_or_gt (E.O z) (top E) with he|he
  · simp [indicator,he.not_gt,pos,max_eq_right (sub_nonpos.mpr he)]
  · simp [indicator,he,hz,pos,max_eq_left (sub_nonneg.mpr he.le)]


private theorem integral_affine (μ : Law) [IsFiniteMeasure μ] (a b k : ℝ) :
    (∫ y in Ioc a b, k - c*(y-a) ∂μ) =
      (k-c*(b-a)) * μ.real (Ioc a b) + c * ∫ y in Ioc a b, b-y ∂μ := by
  rw [show (fun y => k - c*(y-a)) = (fun y => (k-c*(b-a)) + c*(b-y)) by funext y; ring,
    integral_add (integrable_const _) (int_Ioc μ _ _ (by fun_prop)),
    setIntegral_const,smul_eq_mul,integral_const_mul,mul_comm (μ.real _)]

private theorem high_loss (h : E.valid) (hb : E.d < top E) :
    let u := data E
    let H := max (u.loss 0) (u.loss (u.V-u.b))
    (∫ y in Ioc (top E) E.G.V, (1-u.z) * (H-c*(y-top E)) ∂E.ordinary.intensity) +
      c*(∫ w, pos (E.O w-top E) ∂E.ordinary.sample) ≤ u.z*H := by
  have := intensity_finite h
  have := maxLaw_prob h
  let u := data E
  let H := max (u.loss 0) (u.loss (u.V-u.b))
  let B := Ioc (top E) E.G.V
  have hq : 0 < 1-u.z := by
    rw [show u.z = _ from z_eq h,sub_sub_cancel]
    exact F_pos h ((d_pos h).trans hb).le
  have hn : 0 ≤ H-c*(E.G.V-top E) :=
    nonneg_of_mul_nonneg_right ((time_nonneg u le_rfl zero_le_one E.G.V).trans
      (loss_high h hb ⟨top_le h,le_rfl⟩)) hq
  have hm := mul_le_mul_of_nonneg_left (high_prefix h hb (top_le h)) hn
  have hi := mul_le_mul_of_nonneg_left (high_average h hb) c_pos.le
  have hc : (1-u.z) * (∫ y in B, H-c*(y-top E) ∂E.ordinary.intensity) ≤
      ∫ y in B, H-c*(y-top E) ∂maxLaw E := by
    unfold B
    rw [integral_affine,integral_affine]
    unfold u at *
    linarith only [hm,hi]
  dsimp only
  rw [integral_const_mul,excess_high h,← integral_const_mul c]
  refine (add_le_add_left hc _).trans_eq ?_
  unfold B
  rw [← integral_add (int_Ioc _ _ _ (by fun_prop)) (int_Ioc _ _ _ (by fun_prop))]
  simp only [sub_add_cancel]
  rw [setIntegral_const,smul_eq_mul,high_mass h]

private theorem lb_lower (h : E.valid) (hb : E.d < top E) :
    (data E).z + (data E).z^2/2 ≤ (data E).lb := by
  have hz : 0 ≤ (data E).z := by rw [z_eq h]; exact sub_nonneg.mpr (F_le h _)
  have hz' : |(data E).z| < 1 := by
    rw [abs_of_nonneg hz,z_eq h]
    exact sub_lt_self _ (F_pos h ((d_pos h).trans hb).le)
  have hl := sum_le_hasSum (Finset.range 2)
    (fun _ _ => div_nonneg (pow_nonneg hz _) (by positivity))
    (Real.hasSum_pow_div_log_of_abs_lt_one hz')
  norm_num [Finset.sum_range_succ] at hl
  exact hl

theorem cost_loss (h : E.valid) (hb : E.d < top E) :
    let u := data E
    cost E.G (weight u 0 1) + c*(∫ w, pos (E.O w-top E) ∂E.ordinary.sample) ≤
      4*(u.b-u.db)^3/3*(u.l-u.I/(u.g*(u.b-u.d))-u.z-u.z^2/2) +
      u.z*max (u.loss 0) (u.loss (u.V-u.b)) := by
  let u := data E
  let k := 4*(u.b-u.db)^3/3
  let H := max (u.loss 0) (u.loss (u.V-u.b))
  have hk : 0 ≤ k := by
    have hu : 0 ≤ u.b-u.db := sub_nonneg.mpr (db_le h hb)
    unfold k
    positivity
  have hh := cost_split h le_rfl zero_le_one
    (f := fun y => k * ((y-E.d)/(top E-E.d)))
    (g := fun y => (1-u.z) * (H-c*(y-top E))) (by fun_prop) (by fun_prop)
    (fun _ hy => loss_low h hb hy) (fun _ hy => loss_high h hb hy)
  rw [integral_const_mul] at hh
  refine (add_le_add_left hh _).trans ?_
  rw [add_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left ((low_average h hb).trans ?_) hk) (high_loss h hb)
  change _ ≤ (data E).l - (data E).I/(c*(top E-E.d)) - (data E).z - (data E).z^2/2
  linarith only [lb_lower h hb]

end Sharp.Prices.Early
