module

public import ProphetSecretary.Proofs.Prices.AreaData
public import ProphetSecretary.Proofs.Games.MassData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The mass at the distinguished minimum, ran.tex:763–789.
For a fixed failure probability the quantity q Γ is affine in V.
We bound it at the endpoints and interpolate, which gives the same
chord estimate as maximizing first and using convexity. -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace Sharp.Prices.Ordinary
open PS PS.Mass

variable {E : Normal} {a V q α R : ℝ}

private theorem gamma_upper (hV : 0 < V) (hq : 0 < q) :
    q * Γ V q ≤ V * exp (1/V - 1) := by
  have he := log_le_sub_one_of_pos (div_pos (exp_pos (1/V-1)) hq)
  rw [log_div (exp_pos _).ne' hq.ne',log_exp] at he
  rw [Γ,one_div q,log_inv]
  field_simp at he ⊢
  linarith only [he]

private theorem chord (hV : V ∈ Icc 1 1.93) (hq : 0 < q) :
    q * Γ V q ≤ 1 + 0.22*(V-1) := by
  have h1 := gamma_upper zero_lt_one hq
  rw [one_div,inv_one,sub_self,exp_zero,one_mul] at h1
  have h2 : q * Γ 1.93 q ≤ 1.2 := by
    refine (gamma_upper (by norm_num) hq).trans ?_
    rw [show (1:ℝ)/1.93-1 = -(1-1/1.93) by ring,exp_neg,← div_eq_mul_inv,
      div_le_iff₀ (exp_pos _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1-1/1.93) 4) (by norm_num))
    norm_num [Finset.sum_range_succ,Nat.factorial]
  unfold Γ at h1 h2 ⊢
  linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hV.2),
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hV.1),hV.1]

private theorem polynomial (a g b : ℝ) :
    (∫ s in (0:ℝ)..b, (1-s) * (a-g*s)) = a*b-(a+g)*b^2/2+g*b^3/3 := by
  have he (s : ℝ) : (1-s)*(a-g*s) = a-(a+g)*s+g*s^2 := by ring
  simp_rw [he]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_id,integral_pow]
  norm_num
  ring

private theorem gain_lower (ha : 0 ≤ a) (hg : 1 ≤ Γ V q) :
    a^2/2*(1-a/3) ≤ I a V q * Γ V q := by
  let g := Γ V q
  have hg' : 0 < g := zero_lt_one.trans_le hg
  let b := min 1 (a/g)
  have hb : b ∈ Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (div_nonneg ha hg'.le),min_le_left _ _⟩
  have hh : a*b-(a+g)*b^2/2+g*b^3/3 ≤ I a V q := by
    rw [← polynomial]
    have hi (d : ℝ) : IntervalIntegrable (fun s => (1-s)*pos (a-g*s)) volume 0 d :=
      Continuous.intervalIntegrable (by unfold pos; fun_prop) _ _
    refine (intervalIntegral.integral_mono_on hb.1
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hi b)
      (fun s hs => mul_le_mul_of_nonneg_left (le_max_left _ _)
        (sub_nonneg.mpr (hs.2.trans hb.2)))).trans ?_
    refine intervalIntegral.integral_mono_interval le_rfl hb.1 hb.2 ?_ (hi 1)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact mul_nonneg (sub_nonneg.mpr hs.2) (le_max_right _ _)
  have hl : a^2/(2*g)*(1-a/(3*g)) ≤ I a V q := by
    refine le_trans ?_ hh
    rcases le_total a g with h|h
    · rw [show b = a/g from min_eq_right ((div_le_one hg').mpr h)]
      exact le_of_eq (by field_simp; ring)
    rw [show b = 1 from min_eq_left ((one_le_div hg').mpr h)]
    field_simp
    linarith only [pow_nonneg (sub_nonneg.mpr h) 3]
  have hr : a/(3*g) ≤ a/3 :=
    div_le_div_of_nonneg_left ha (by norm_num) (by change 1 ≤ g at hg; linarith only [hg])
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hl hg'.le)
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left hr 1) (by positivity : 0 ≤ a^2/2)).trans_eq ?_
  field_simp
  unfold g
  ring

theorem mass_of_estimates (h : E.valid) (hl : 1.3606 < E.G.V) (hu : E.G.V < 1.93)
    (he : ∃ q α R, Estimates E E.G.V q α R) :
    let u := data E
    (1-u.g)*u.a^2*(1-u.a/3)/(2*u.g*(u.a-u.d)*(1+0.22*(u.V-1))) ≤ u.p := by
  obtain ⟨q,α,R,he⟩ := he
  have hq := (Area.q_range h).1.trans_le he.q_mem.1
  have hv : E.G.V ∈ Icc 1 1.93 := ⟨by linarith only [hl],hu.le⟩
  have hg : 1 ≤ Γ E.G.V q := le_add_of_nonneg_right
    (mul_nonneg (zero_le_one.trans hv.1) (log_nonneg ((one_le_div hq).mpr he.q_mem.2)))
  have hp : 0 ≤ E.p := measureReal_nonneg
  have hd := sub_pos.mpr (Area.d_lt h)
  have hc := Area.c_pos
  have hα : 1-c ≤ α := (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr he.q_mem.1) he.r_mem.1)).trans he.expiry
  have hI : 0 ≤ I E.a E.G.V q := intervalIntegral.integral_nonneg zero_le_one fun s hs =>
    mul_nonneg (sub_nonneg.mpr hs.2) (le_max_right _ _)
  have hg' := gain_lower ((Area.d_pos h).trans (Area.d_lt h)).le hg
  have hgain := mul_le_mul_of_nonneg_left hg' (sub_nonneg.mpr Area.c_lt_one.le)
  have hh := (mul_le_mul_of_nonneg_right hα hI).trans he.gain
  have hh' := mul_le_mul_of_nonneg_right hh (zero_le_one.trans hg)
  have hh'' := mul_le_mul_of_nonneg_left (chord hv hq)
    (show 0 ≤ (E.a-E.d)*c*E.p by positivity)
  change (1-c)*E.a^2*(1-E.a/3)/(2*c*(E.a-E.d)*(1+0.22*(E.G.V-1))) ≤ E.p
  have hv' := sub_nonneg.mpr hv.1
  rw [div_le_iff₀ (by positivity)]
  linarith only [hgain,hh',hh'']

end Sharp.Prices.Ordinary
