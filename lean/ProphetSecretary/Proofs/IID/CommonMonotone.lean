module

public import ProphetSecretary.Proofs.IID.CommonSchedule
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Endpoint tests for the common cutoff, and the short initial interval.
The latter uses a quadratic lower bound on the logarithm. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Set
namespace Sharp.IID.Common

variable {g l r x : ℝ}

private def κ (g x : ℝ) := g * exp (-x) / A g x

private theorem Apositive (hg : g ∈ Ioo (0:ℝ) 1) (hx : 0 ≤ x) : 0 < A g x :=
  mul_pos (k_pos hg hx) (exp_pos _)

private theorem κpos (hg : g ∈ Ioo (0:ℝ) 1) (hx : 0 ≤ x) : 0 < κ g x :=
  div_pos (mul_pos hg.1 (exp_pos _)) (Apositive hg hx)

private theorem dA (hg : g ∈ Ioo (0:ℝ) 1) (hx : 0 ≤ x) :
    HasDerivAt (A g) (-(1-θ g x)*A g x) x := by
  have d := hasDerivAt_id' x
  have dk : HasDerivAt (k g) (-x*(g*exp (-x))) x := by
    have e := (((d.const_add 1).const_mul g).mul d.neg.exp).const_add (1-g)
    convert e using 1
    · rfl
    simp only [Pi.neg_apply]
    ring
  have dh := dk.mul (d.neg.mul ((θ_deriv hg hx).const_sub 1)).exp
  rw [← kφ hg hx] at dh
  convert dh using 1
  · rfl
  simp only [A,Pi.neg_apply,Pi.mul_apply]
  ring

private theorem dκ (hg : g ∈ Ioo (0:ℝ) 1) (hx : 0 ≤ x) :
    HasDerivAt (κ g) (-θ g x * κ g x) x := by
  have hA := Apositive hg hx
  have dh := ((hasDerivAt_id' x).neg.exp.const_mul g).div (dA hg hx) hA.ne'
  convert dh using 1
  · rfl
  simp only [κ,Pi.neg_apply]
  field_simp
  ring

private theorem κanti (hg : g ∈ Ioo (0:ℝ) 1) : AntitoneOn (κ g) (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => -θ g x * κ g x)
    (convex_Ici _) (fun x hx => (dκ hg hx).continuousAt.continuousWithinAt)
    (fun x hx => (dκ hg (interior_subset hx)).hasDerivWithinAt) ?_
  intro x hx
  have hx' : 0 ≤ x := interior_subset hx
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (θ_nn hg hx')) (κpos hg hx').le

private theorem κle (hg : g ∈ Ioo (0:ℝ) 1) (hx : 0 ≤ x) : κ g x ≤ g := by
  have he : κ g 0 = g := by simp [κ,A,k]
  exact (κanti hg (mem_Ici.mpr le_rfl) hx hx).trans_eq he

private theorem hmono (hg : g ∈ Ioo (0:ℝ) 1) (hl : 0 < l) (hlr : l ≤ r) :
    h g l ≤ h g r := by
  have hr := hl.trans_le hlr
  have hκ := κpos hg hr.le
  have hc := strictConcaveOn_log_Ioi.concaveOn.2
    (mem_Ioi.mpr (show 0 < 1+r*κ g r by positivity)) (mem_Ioi.mpr zero_lt_one)
    (div_nonneg hl.le hr.le) (sub_nonneg.mpr ((div_le_one hr).mpr hlr)) (add_sub_cancel ..)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,log_one,mul_zero,add_zero,
    show l/r*(1+r*κ g r) + (1-l/r)*1 = 1+l*κ g r by field_simp; ring] at hc
  change 1-log (1+l*κ g l)/l ≤ 1-log (1+r*κ g r)/r
  apply sub_le_sub_left
  rw [le_div_iff₀ hl,show log (1+r*κ g r)/r*l = l/r*log (1+r*κ g r) by ring]
  exact hc.trans (log_le_log (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (κanti hg hl.le hr.le hlr) hl.le)))

private theorem hlow (hg : g ∈ Ioo (0:ℝ) 1) (hx : 0 < x) : 1-g ≤ h g x := by
  have hk := κpos hg hx.le
  have hh := log_le_sub_one_of_pos (show 0 < 1+x*κ g x by positivity)
  rw [add_sub_cancel_left] at hh
  exact sub_le_sub_left ((div_le_iff₀ hx).mpr
    (hh.trans ((mul_le_mul_of_nonneg_left (κle hg hx.le) hx.le).trans_eq (mul_comm _ _)))) 1

theorem cell (g l r x : ℝ) (hg : g ∈ Ioo (0:ℝ) 1) (hl : 0 < l) (hx : x ∈ Icc l r)
    (ht : θ g r ≤ h g l) (hs : h g r * A g l ≤ 1-g) :
    θ g x ≤ h g x ∧ h g x * A g x ≤ 1-g := by
  have hxp := hl.trans_le hx.1
  have hr := hxp.trans_le hx.2
  have h₁ := hmono hg hl hx.1
  have h₂ := hmono hg hxp hx.2
  have hθ (y : ℝ) (hy : y ∈ Icc l r) : θ g y ≤ θ g r :=
    (θ_mono hg).monotoneOn (hl.le.trans hy.1) hr.le hy.2
  have hmax : h g l ≤ 1 := by
    have hk := κpos hg hl.le
    exact sub_le_self _ (div_nonneg (log_nonneg (le_add_of_nonneg_right
      (mul_nonneg hl.le hk.le))) hl.le)
  have ha : AntitoneOn (A g) (Icc l r) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun y => -(1-θ g y)*A g y)
      (convex_Icc _ _) (fun y hy => (dA hg (hl.le.trans hy.1)).continuousAt.continuousWithinAt)
      (fun y hy => (dA hg (hl.le.trans (interior_subset hy).1)).hasDerivWithinAt) ?_
    intro y hy
    have he := interior_subset hy
    exact mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sub_nonneg.mpr ((hθ _ he).trans (ht.trans hmax))))
      (Apositive hg (hl.le.trans he.1)).le
  exact ⟨(hθ x hx).trans (ht.trans h₁),(mul_le_mul h₂
    (ha (left_mem_Icc.mpr (hx.1.trans hx.2)) hx hx.1) (Apositive hg hxp.le).le
    ((sub_nonneg.mpr hg.2.le).trans (hlow hg hr))).trans hs⟩


private theorem θ_bound (hg : g ∈ Ioo (0:ℝ) 1) (hx : 0 ≤ x) : θ g x ≤ x*g := by
  have hc : ContinuousOn (φ g) (Icc 0 x) :=
    fun z hz => (φ_cont hg hz.1).continuousWithinAt
  have hi := hc.intervalIntegrable_of_Icc hx (μ := volume)
  have he : (∫ _ in (0:ℝ)..x, g) = x*g := by simp
  rw [← he]
  apply intervalIntegral.integral_mono_on hx hi intervalIntegrable_const
  intro z hz
  have hd : 1 ≤ (1-g)*exp z + g*(1+z) := by
    have hu := mul_le_mul_of_nonneg_left (one_le_exp_iff.mpr hz.1) (sub_nonneg.mpr hg.2.le)
    linarith only [hu,mul_nonneg hg.1.le hz.1]
  exact div_le_self hg.1.le hd

private theorem k_bound (hg : g ∈ Ioo (0:ℝ) 1) (x : ℝ) : k g x ≤ 1 := by
  have hh := mul_le_mul_of_nonneg_right (add_one_le_exp x) (exp_pos (-x)).le
  rw [← exp_add,add_neg_cancel,exp_zero,add_comm x] at hh
  rw [k,mul_assoc]
  linarith only [mul_le_mul_of_nonneg_left hh hg.1.le]

private theorem κ_bound (hg : g ∈ Ioo (0:ℝ) 1) (hx : 0 ≤ x) :
    g*(1-x*θ g x) ≤ κ g x := by
  have he : κ g x * k g x = g * exp (-(x*θ g x)) := by
    have hk := k_pos hg hx
    rw [κ,A,show -(x*θ g x) = -x - -x*(1-θ g x) by ring,exp_sub]
    field_simp
  calc
    _ ≤ g*exp (-(x*θ g x)) := mul_le_mul_of_nonneg_left
      (by rw [sub_eq_neg_add]; exact add_one_le_exp _) hg.1.le
    _ ≤ _ := he.ge.trans (mul_le_of_le_one_right (κpos hg hx).le (k_bound hg x))

private theorem h_bound (hg : g ∈ Ioo (0:ℝ) 1) (hx : 0 < x) :
    h g x ≤ 1-g + x * (g*θ g x + g^2/2) := by
  have hu : ∀ t : ℝ, 0 ≤ t → t-t^2/2 ≤ log (1+t) := by
    intro t ht
    refine le_trans ?_ (le_log_one_add_of_nonneg ht)
    rw [le_div_iff₀ (by positivity : 0 < t+2)]
    linarith only [pow_nonneg ht 3]
  have hk := κpos hg hx.le
  have hh : κ g x - x*(κ g x)^2/2 ≤ log (1+x*κ g x)/x := by
    rw [le_div_iff₀ hx]
    exact le_trans (by apply le_of_eq; ring) (hu _ (mul_nonneg hx.le hk.le))
  change 1-log (1+x*κ g x)/x ≤ _
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk.le (κle hg hx.le) 2) hx.le
  linarith only [hh,hs,κ_bound hg hx.le]

private theorem A_bound (hg : g ∈ Ioo (0:ℝ) 1) (hx : 0 ≤ x) :
    (1+x*(1-θ g x))*A g x ≤ 1 := by
  rw [A,← mul_assoc,mul_comm _ (k g x),mul_assoc]
  have he : exp (x*(1-θ g x)) * exp (-x*(1-θ g x)) = 1 := by
    rw [← exp_add,neg_mul,add_neg_cancel,exp_zero]
  have h₁ := mul_le_mul_of_nonneg_right (add_one_le_exp (x*(1-θ g x)))
    (exp_pos (-x*(1-θ g x))).le
  rw [add_comm _ 1,he] at h₁
  exact (mul_le_of_le_one_right (k_pos hg hx).le h₁).trans (k_bound hg x)

theorem small (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 0.01) :
    θ 0.722635390 x ≤ h 0.722635390 x ∧
      h 0.722635390 x * A 0.722635390 x ≤ 1-0.722635390 := by
  let g : ℝ := 0.722635390
  have hg : g ∈ Ioo (0:ℝ) 1 := by norm_num [g]
  have hθ := (θ_bound hg hx.1.le).trans (mul_le_mul_of_nonneg_right hx.2 hg.1.le)
  refine ⟨hθ.trans ((show 0.01*g ≤ 1-g by norm_num [g]).trans (hlow hg hx.1)),?_⟩
  have hh : g*θ g x + g^2/2 ≤ (1-g)*(1-θ g x) := by
    have he : 0.01*g + g^2/2 ≤ 1-g := by norm_num [g]
    linarith only [he,hθ]
  have hmax : h g x ≤ (1-g)*(1+x*(1-θ g x)) := by
    apply (h_bound hg hx.1).trans
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh hx.1.le)).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_right hmax (Apositive hg hx.1.le).le).trans ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_right (sub_nonneg.mpr hg.2.le) (A_bound hg hx.1.le)

end Sharp.IID.Common
