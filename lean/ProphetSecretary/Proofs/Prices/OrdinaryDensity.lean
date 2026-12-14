module

public import ProphetSecretary.Proofs.Prices.Area
public import ProphetSecretary.Proofs.Prices.EarlyMean
public import ProphetSecretary.Proofs.Prices.DensityIntegrability
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integrated density constraints and the support estimate of ran:29.
The argument applies to every distinguished support point above d,
so we can average the resulting distance bound directly. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal NNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Ordinary
open Game PS Area
variable {E : Normal} {x y ρ : ℝ}

private theorem R_ac (h : E.valid) (hx : 0 ≤ x) (hxy : x ≤ y) :
    AbsolutelyContinuousOnInterval (E.G.R 1) x y := by
  let T := T₀ E.rate
  have ht : 0 < T := Movement.T₀_pos _
  let K : ℝ≥0 := ⟨T⁻¹,(inv_pos.mpr ht).le⟩
  have aux {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
      dist (E.G.R 1 r) (E.G.R 1 t) ≤ K * dist r t := by
    rw [dist_comm,dist_comm r,Real.dist_eq,Real.dist_eq,abs_of_nonneg
      (sub_nonneg.mpr (R_mono h hrt)),abs_of_nonneg (sub_nonneg.mpr hrt)]
    exact (le_inv_mul_iff₀ ht).mpr (lip_R h hr hrt)
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K:=K)
  rw [uIcc_of_le hxy]
  refine LipschitzOnWith.of_dist_le_mul fun r hr t ht' => ?_
  rcases le_total r t with hrt|hrt
  · exact aux (hx.trans hr.1) hrt
  rw [dist_comm,dist_comm r]
  exact aux (hx.trans ht'.1) hrt

private theorem weighted (h : E.valid) (hb : E.d < top E) :
    (∫ x in E.d..top E, (top E-x)*deriv (E.G.R 1) x) = (data E).I := by
  have hr := R_ac h (d_pos h).le hb.le
  let W (x : ℝ) := top E-x
  have hw : AbsolutelyContinuousOnInterval W E.d (top E) := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K:=1)
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
    simp only [W,NNReal.coe_one,one_mul,Real.dist_eq,sub_sub_sub_cancel_left,abs_sub_comm y x]
    exact le_rfl
  have hd : deriv W = fun _ => -1 :=
    funext fun x => ((hasDerivAt_id' x).const_sub (top E)).deriv
  have he := hw.integral_deriv_mul_eq_sub hr
  have hi : IntervalIntegrable (E.G.R 1) volume E.d (top E) := (R_mono h).intervalIntegrable
  have hc : Continuous W := continuous_const.sub continuous_id
  rw [hd,intervalIntegral.integral_add (hi.const_mul _) (hr.intervalIntegrable_deriv.continuousOn_mul
    hc.continuousOn),intervalIntegral.integral_const_mul] at he
  unfold W at he
  change _ = ∫ x in E.d..top E, E.G.R 1 x-E.G.R 1 E.d
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const,intervalIntegral.integral_const,
    smul_eq_mul]
  linarith only [he]

private theorem left_area (h : E.valid) (hρ : ∀ᵐ x ∂volume.restrict (Ioo E.d E.a),
    ρ ≤ deriv (E.G.R 1) x) :
    ρ * (E.a-E.d)^2 / 2 ≤ ∫ x in E.d..E.a, E.G.R 1 x - E.G.R 1 E.d := by
  have hi : IntervalIntegrable (fun x => x-E.d) volume E.d E.a :=
    (continuous_id.sub continuous_const).intervalIntegrable _ _
  have he : (∫ x in E.d..E.a, ρ*(x-E.d)) = ρ * (E.a-E.d)^2 / 2 := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
      (f:=fun x : ℝ => x) (continuous_id.intervalIntegrable _ _) intervalIntegrable_const,
      integral_id,intervalIntegral.integral_const,smul_eq_mul]
    ring
  rw [← he]
  refine intervalIntegral.integral_mono_on (d_lt h).le (hi.const_mul _)
    ((R_mono h).intervalIntegrable.sub intervalIntegrable_const) ?_
  intro x hx
  have hr := R_ac h (d_pos h).le hx.1
  have ht := intervalIntegral.integral_mono_ae_restrict hx.1
    (intervalIntegrable_const (c:=ρ)) hr.intervalIntegrable_deriv (by
      rw [← restrict_Ioo_eq_restrict_Icc]
      exact ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl hx.2) le_rfl) hρ)
  rw [hr.integral_deriv_eq_sub,intervalIntegral.integral_const,smul_eq_mul,mul_comm] at ht
  exact ht

/-- The area gained below a is bounded by the deficit above a. -/
private theorem balance (h : E.valid) (hy : E.d < y) (hs : supports E.D y) :
    (∫ x in E.d..E.a, E.G.R 1 x - E.G.R 1 E.d) ≤
      ∫ x in E.a..y, E.G.R 1 y - E.G.R 1 x := by
  have := sample_prob (obound h)
  have ha := a_le h hy hs
  have ht := (d_pos h).trans hy
  have he : E.G.excess 1 y ≤ E.F y*(y-E.a) + E.q*E.a := by
    have h1 := (integrable_const (μ := E.ordinary.sample) (y-E.a)).indicator (F_meas E y)
    have h2 := (integrable_const (μ := E.ordinary.sample) E.a).indicator (zero_meas E)
    rw [Area.excess h]
    have hi := integral_mono_ae (excess_int h y) (h1.add h2) (by
      filter_upwards [ordinary_gap h] with z hz
      by_cases he : E.O z = 0
      · simp [he,ht.le,pos]
      have hu := hz.resolve_left he
      simp only [Pi.add_apply,Set.indicator,mem_ofPred_eq,he,ite_false,add_zero,pos]
      split <;> apply max_le <;> linarith)
    simp only [Pi.add_def] at hi
    rw [integral_add h1 h2,integral_indicator (F_meas E _),integral_indicator (zero_meas E),
      setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul] at hi
    exact hi
  have hd := Cal.A_deriv (bound h) h.1.1.2.1 h.1.2.1 1
  have hg := ((cal h).1 0 (active h)).2.1
  have hgap := (hg _ hs).trans (hg _ (d_support h)).symm
  rw [gap,gap,excess_d h] at hgap
  have hi {x z : ℝ} : IntervalIntegrable (E.G.R 1) volume x z :=
    (R_mono h).intervalIntegrable
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
    intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi,
    intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul,
    (R_cal h ht hs).1,R_d h]
  linarith only [hgap,mul_le_mul_of_nonneg_left he c_pos.le]

private theorem right_area (h : E.valid) (hy : E.a ≤ y) :
    T₀ E.rate * (∫ x in E.a..y, E.G.R 1 y - E.G.R 1 x) ≤ (y-E.a)^2 / 2 := by
  have hi : IntervalIntegrable (E.G.R 1) volume E.a y := (R_mono h).intervalIntegrable
  have hj : IntervalIntegrable (fun x => y-x) volume E.a y :=
    (continuous_const.sub continuous_id).intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.integral_mono_on hy ((intervalIntegrable_const.sub hi).const_mul _)
    hj (fun x hx => lip_R h (((d_pos h).trans (d_lt h)).le.trans hx.1) hx.2)).trans_eq ?_
  rw [intervalIntegral.integral_sub (g:=fun x : ℝ => x) intervalIntegrable_const
    (continuous_id.intervalIntegrable _ _),integral_id,intervalIntegral.integral_const,smul_eq_mul]
  ring

private theorem distance (h : E.valid) (hr : 0 ≤ ρ)
    (hρ : ∀ᵐ x ∂volume.restrict (Ioo E.d E.a), ρ ≤ deriv (E.G.R 1) x)
    (hy : E.d < y) (hs : supports E.D y) :
    (E.a-E.d)*(1+√(T₀ E.rate*ρ)) ≤ y-E.d := by
  have ht := Movement.T₀_pos E.rate
  have ha := a_le h hy hs
  have hl := (mul_le_mul_of_nonneg_left
    ((left_area h hρ).trans (balance h hy hs)) ht.le).trans (right_area h ha)
  have hw : (E.a-E.d)*√(T₀ E.rate*ρ) ≤ y-E.a := by
    apply (sq_le_sq₀ (mul_nonneg (sub_nonneg.mpr (d_lt h).le) (sqrt_nonneg _))
      (sub_nonneg.mpr ha)).mp
    rw [mul_pow,sq_sqrt (mul_nonneg ht.le hr)]
    linarith only [hl]
  linarith only [hw]

private theorem contact (h : E.valid) (hb : E.d < top E) (hr : 0 ≤ ρ)
    (hρ : ∀ᵐ x ∂volume.restrict (Ioo E.d E.a), ρ ≤ deriv (E.G.R 1) x) :
    1-((data E).db-E.d)/((E.a-E.d)*(1+√(T₀ E.rate*ρ))) ≤ E.p := by
  have := D_prob h
  let L := (E.a-E.d)*(1+√(T₀ E.rate*ρ))
  have hL : 0 < L := mul_pos (sub_pos.mpr (d_lt h)) (add_pos_of_pos_of_nonneg
    zero_lt_one (sqrt_nonneg _))
  have hi : Integrable (fun y => y) E.D := ((bound h).2.2.1 0 (active h)).1.2.2
  have hc : MeasurableSet ({E.d}ᶜ : Set ℝ) := (measurableSet_singleton _).compl
  have he : (∫ y, ({E.d}ᶜ : Set ℝ).indicator (fun _ => L) y ∂E.D) ≤
      ∫ y, y-E.d ∂E.D := by
    refine integral_mono_ae ((integrable_const _).indicator hc) (hi.sub (integrable_const _)) ?_
    filter_upwards [Early.D_ge h,Cal.support_ae E.D] with y hy hs
    rcases hy.eq_or_lt with rfl|hy
    · simp
    rw [indicator_of_mem (show y ∈ ({E.d}ᶜ : Set ℝ) from hy.ne')]
    exact distance h hr hρ hy hs
  rw [integral_indicator_const _ hc,smul_eq_mul,
    probReal_compl_eq_one_sub (measurableSet_singleton _),integral_sub hi (integrable_const _),
    integral_const,probReal_univ,one_smul,← Early.db_eq h hb] at he
  exact sub_le_comm.mpr ((le_div_iff₀ hL).mpr he)

theorem densities (h : E.valid) (hb : E.d < top E)
    (hd : ∀ s, (data E).lowerTime s → ∀ᵐ x ∂volume.restrict (Ioo E.d (top E)),
      (data E).density s x ≤ deriv (E.G.R 1) x) :
    (data E).densities := by
  intro s hs
  have hi := Density.density_integrable h hs
  have hr := R_ac h (d_pos h).le hb.le
  have hle := hd s hs
  rw [restrict_Ioo_eq_restrict_Icc] at hle
  refine ⟨?_,?_,?_⟩
  · exact (intervalIntegral.integral_mono_ae_restrict hb.le hi hr.intervalIntegrable_deriv
      hle).trans_eq (hr.integral_deriv_eq_sub.trans (mass h hb))
  · have hc : Continuous (fun x => top E-x) := continuous_const.sub continuous_id
    refine le_trans ?_ (weighted h hb).le
    apply intervalIntegral.integral_mono_ae_restrict hb.le (hi.continuousOn_mul hc.continuousOn)
      (hr.intervalIntegrable_deriv.continuousOn_mul hc.continuousOn)
    filter_upwards [hle,ae_restrict_mem measurableSet_Icc] with x hx hx'
    exact mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hx'.2)
  · intro ρ hr hρ
    apply contact h hb hr
    have ha := a_le h hb (top_support h)
    have hda : Ioo E.d E.a ⊆ Ioo E.d (top E) := Ioo_subset_Ioo le_rfl ha
    filter_upwards [hρ,ae_mono (Measure.restrict_mono hda le_rfl) (hd s hs)] with x hx hx'
    exact hx.trans hx'

end Sharp.Prices.Ordinary
