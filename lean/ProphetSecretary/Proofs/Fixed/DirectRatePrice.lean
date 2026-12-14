module

public import ProphetSecretary.Proofs.Fixed.DirectRateProduct
public import ProphetSecretary.Proofs.Fixed.DirectCutoffSpent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Rate bounds for both thresholds. The two weights in the pending
price sum to s where both are present. For the spent price we use the
same representation with coincident upper endpoints. -/

@[expose] public section
noncomputable section
namespace Sharp.Fixed.DirectCheck.Parameter
open Set MeasureTheory Real Loss intervalIntegral

variable {l L a s t : ℝ}

private def price (s t r : ℝ) :=
  ((∫ v in (0:ℝ)..s, (s-v)*exp (-r*v)) + (∫ v in (0:ℝ)..t, v*exp (-r*v)))/s

private theorem lin_int (w : ℝ → ℝ) (hw : Continuous w) (t α β p q r : ℝ) :
    α*(∫ v in (0:ℝ)..t, w v * exp (-p*v)) + β*(∫ v in (0:ℝ)..t, w v * exp (-q*v)) -
      (∫ v in (0:ℝ)..t, w v * exp (-r*v)) =
    ∫ v in (0:ℝ)..t, w v * (α*exp (-p*v)+β*exp (-q*v)-exp (-r*v)) := by
  have hi (c : ℝ) : IntervalIntegrable (fun v => w v * exp (-c*v)) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((hi p).const_mul α) ((hi q).const_mul β),
    ← intervalIntegral.integral_sub (((hi p).const_mul α).add ((hi q).const_mul β)) (hi r)]
  exact intervalIntegral.integral_congr (fun _ _ => by ring)

private theorem compare (hs : s ∈ unit) (ht : t ∈ Icc 0 s)
    (α β p q r : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (hn : ∀ v ∈ unit, 0 ≤ g v)
    (he : ∀ v ∈ unit, α*exp (-p*v)+β*exp (-q*v)-exp (-r*v) ≤ g v) :
    α*price s t p + β*price s t q - price s t r ≤ ∫ v in (0:ℝ)..1, g v := by
  have hi : IntervalIntegrable g volume 0 1 := hg.intervalIntegrable (0:ℝ) 1
  rcases hs.1.eq_or_lt with h|h
  · rw [← h]
    simpa [price] using intervalIntegral.integral_nonneg (μ:=volume) zero_le_one hn
  let f := fun v => α*exp (-p*v)+β*exp (-q*v)-exp (-r*v)
  have hf : Continuous f := by unfold f; fun_prop
  have hu : (∫ v in (0:ℝ)..s, (s-v)*f v) ≤ (∫ v in (0:ℝ)..s, (s-v)*g v) :=
    integral_mono_on h.le (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (fun v hv => mul_le_mul_of_nonneg_left (he v ⟨hv.1,hv.2.trans hs.2⟩) (sub_nonneg.mpr hv.2))
  have hv : (∫ v in (0:ℝ)..t, v*f v) ≤ (∫ v in (0:ℝ)..s, v*g v) := by
    refine le_trans (integral_mono_on ht.1 (Continuous.intervalIntegrable (by fun_prop) _ _)
      (g:=fun v => v*g v) (Continuous.intervalIntegrable (by fun_prop) _ _)
      (fun v hv => mul_le_mul_of_nonneg_left (he v ⟨hv.1,hv.2.trans (ht.2.trans hs.2)⟩) hv.1)) ?_
    refine integral_mono_interval le_rfl ht.1 ht.2 ?_ (Continuous.intervalIntegrable (by fun_prop) _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact mul_nonneg hv.1.le (hn v ⟨hv.1.le,hv.2.trans hs.2⟩)
  have hh := add_le_add hu hv
  rw [← integral_add (f:=fun v => (s-v)*g v) (g:=fun v => v*g v)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    show (fun v => (s-v)*g v + v*g v) = (fun v => s*g v) by funext v; ring,
    intervalIntegral.integral_const_mul] at hh
  have hm : (∫ v in (0:ℝ)..s, g v) ≤ ∫ v in (0:ℝ)..1, g v := by
    refine integral_mono_interval le_rfl h.le hs.2 ?_ hi
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact hn v (Ioc_subset_Icc_self hv)
  unfold f at hh
  rw [← lin_int (fun v => s-v) (by fun_prop),← lin_int (fun v => v) (by fun_prop)] at hh
  unfold price
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,← sub_div,div_le_iff₀ h]
  linarith only [hh,mul_le_mul_of_nonneg_left hm h.le]

private theorem price_smooth (hl : 0 < l) (hs : s ∈ unit) (ht : t ∈ Icc 0 s) :
    Smooth (Icc l L) (price s t) := by
  constructor
  · intro p hp q _ hpq
    have hm := compare hs ht 0 1 p q p (g:=fun _ => 0) continuous_const (fun _ _ => le_rfl)
      (fun v hv => by
        simpa only [zero_mul,zero_add,one_mul,sub_nonpos] using
          exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hpq) hv.1))
    have hd := compare hs ht 1 0 p q q (g:=fun v => v*(q-p)) (by fun_prop)
      (fun _ hv => mul_nonneg hv.1 (sub_nonneg.mpr hpq))
      (fun v hv => by simpa using exp_diff (hl.le.trans hp.1) hpq hv.1)
    rw [intervalIntegral.integral_mul_const,integral_id] at hd
    exact ⟨by simpa using hm,by simpa using hd⟩
  refine (upper_iff (convex_Icc l L)).mpr ?_
  intro p hp q hq hpq α β hα hβ he
  let K := α*β*(q-p)^2/2
  have hk : 0 ≤ K := div_nonneg (mul_nonneg (mul_nonneg hα hβ) (sq_nonneg _)) (by norm_num)
  have hu := compare hs ht α β p q (α*p+β*q) (g:=fun v => v^2*K)
    (by fun_prop) (fun v _ => mul_nonneg (sq_nonneg _) hk)
    (fun v hv => (upper_iff (convex_Icc l L)).mp
      (exp_upper (convex_Icc l L) (fun _ hu => hl.le.trans hu.1) hv.1) p hp q hq hpq α β hα hβ he)
  rw [intervalIntegral.integral_mul_const,integral_pow] at hu
  norm_num [K] at hu
  exact sub_le_iff_le_add.mpr hu

private theorem first_moment (hl : 0 < l) (t : ℝ) :
    (∫ v in (0:ℝ)..t, v*exp (-l*v)) = (I l t - t*exp (-l*t))/l := by
  let f := fun v => (I l v - v*exp (-l*v))/l
  have hd (v : ℝ) : HasDerivAt f (v*exp (-l*v)) v := by
    have he := ((hasDerivAt_id' v).const_mul (-l)).exp
    convert ((((he.const_sub 1).div_const l).fun_sub ((hasDerivAt_id' v).fun_mul he)).div_const l)
      using 1
    all_goals try rfl
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
    (Continuous.intervalIntegrable (by fun_prop) _ _),show f 0 = 0 by simp [f,I],sub_zero]

private theorem ordinary (hl : 0 < l) (s : ℝ) :
    (∫ v in (0:ℝ)..s, exp (-l*v)) = I l s := by
  rw [integral_comp_mul_left exp (neg_ne_zero.mpr hl.ne'),integral_exp,mul_zero,
    exp_zero,smul_eq_mul,I]
  field_simp
  ring

private theorem price_formula (hl : 0 < l) (s t : ℝ) :
    price s t l = (s-I l s + I l t - t*exp (-l*t))/(s*l) := by
  unfold price
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),intervalIntegral.integral_const_mul,
    ordinary hl,first_moment hl,first_moment hl,div_mul_eq_div_div_swap]
  congr 1
  unfold I
  field_simp
  ring

private theorem smooth_ext {f g : ℝ → ℝ} (hf : Smooth (Icc l L) f)
    (h : EqOn f g (Icc l L)) : Smooth (Icc l L) g := by
  constructor
  · intro p hp q hq hpq
    rw [← h hp,← h hq]
    exact hf.slope p hp q hq hpq
  · exact hf.curv.congr (fun _ hx => congrArg (· - _) (h hx))

theorem pending_smooth (hl : 0 < l) (_hu : L ≤ 0.65) (ha : a ∈ Ioo (0:ℝ) 1) (hs : s ∈ unit) :
    Smooth (Icc l L) (fun r => (affine r a).U s) := by
  have ht : pos (s-a) ∈ Icc 0 s :=
    ⟨le_max_right _ _,max_le (sub_le_self _ ha.1.le) hs.1⟩
  exact smooth_ext (price_smooth hl hs ht) (fun _ hr => price_formula (hl.trans_le hr.1) s _)

theorem spent_smooth (hl : 0 < l) (_hu : L ≤ 0.65) (ha : a ∈ Ioo (0:ℝ) 1) (hs : s ∈ unit) :
    Smooth (Icc l L) (fun r => spentExt r a s) := by
  rcases lt_or_ge s a with h|h
  · simp only [spentExt,ite_eq_left h]
    constructor
    · intro p _ q _ hpq
      exact ⟨le_rfl,by linarith⟩
    refine (upper_iff (convex_Icc l L)).mpr ?_
    intro p hp q hq hpq α β hα hβ he
    rw [← add_mul,he,one_mul,sub_self]
    exact mul_nonneg (by norm_num) (div_nonneg
      (mul_nonneg (mul_nonneg hα hβ) (sq_nonneg _)) (by norm_num))
  have ht : s-a ∈ unit := ⟨sub_nonneg.mpr h,(sub_le_self _ ha.1.le).trans hs.2⟩
  refine smooth_ext (price_smooth hl ht (right_mem_Icc.mpr ht.1)) ?_
  intro r hr
  have hr' := hl.trans_le hr.1
  simp only [spentExt,ite_eq_right (not_lt.mpr h),affine,price_formula hr']
  unfold I
  rcases ht.1.eq_or_lt with he|he
  · rw [← he]; simp
  field_simp
  ring

end Sharp.Fixed.DirectCheck.Parameter
