module

public import ProphetSecretary.Proofs.Fixed.LossPair
import ProphetSecretary.Proofs.Windows.Percentile
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical
namespace Sharp.Fixed.Loss


/-! Section fix.tex:706–722 and 791–819. We use increasing percentiles
u = 1 - ρ/k. This includes all the ranks in the interval of an atom. -/

open Sharp.Windows.Percentile
variable {F : Reduction} {i : ℕ}

theorem tails_at_floor (h : F.base) (hi : i ∈ F.labels) :
    F.tail i F.d = F.E.pᵢ i := by
  apply measureReal_congr
  filter_upwards [(h.2.2.2.2.2.2.2.2.2.2 i hi).2.1] with x hx
  rcases hx with rfl | hx
  · simp [(d_pos h).not_gt]
  · exact iff_of_true hx ((d_pos h).trans hx)

private theorem ae_pos {μ : Law} [IsProbabilityMeasure μ] (hμ : μ.real (Ioi 0) = 1) :
    ∀ᵐ x ∂μ, 0 < x := by
  have hh := probReal_compl_eq_one_sub (μ := μ) (s := Ioi 0) measurableSet_Ioi
  rw [hμ,sub_self] at hh
  exact ae_iff.mpr ((measureReal_eq_zero_iff).mp hh)

theorem logDraw_pos (h : F.base) (hi : i ∈ F.labels) : ∀ᵐ x ∂F.logDraw i, 0 < x := by
  have := logDraw_prob h hi
  apply ae_pos
  have hh := logDraw_tail h hi (d_pos h).le
  have he : F.logTail i F.d = F.E.kᵢ i := by rw [Reduction.logTail,tails_at_floor h hi]; rfl
  simpa [he,Reduction.normalizeMark,(rate_pos h hi).ne'] using hh

theorem draw_pos (h : F.base) (hi : i ∈ F.labels) : ∀ᵐ x ∂F.draw i, 0 < x := by
  have := draw_prob h hi
  apply ae_pos
  simpa [tails_at_floor h hi,Reduction.normalizeMark,(success_mem h hi).1.ne'] using
    draw_tail h hi (d_pos h).le

theorem logDraw_bounded (h : F.base) (hi : i ∈ F.labels) {H : ℝ} (hb : F.bounded (F.G*H)) :
    ∀ᵐ x ∂F.logDraw i, x ∈ Ioc (0:ℝ) H := by
  have := prob h hi
  have hz : F.tail i (F.d+F.G*H) = 0 := by
    apply (measureReal_eq_zero_iff).mpr
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hb i hi] with y hy
    exact not_lt.mpr (by linarith)
  have hn : 0 ≤ F.d+F.G*H := by
    by_contra! h'
    have hh : F.E.pᵢ i ≤ F.tail i (F.d + F.G*H) := measureReal_mono (Ioi_subset_Ioi h'.le)
    exact (success_mem h hi).1.not_ge (hh.trans hz.le)
  have hu := logDraw_le h hi hn (by simp [Reduction.logTail,hz])
  rw [Reduction.normalizeMark, add_sub_cancel_left, mul_div_cancel_left₀ _ (scale_pos h).ne'] at hu
  exact (logDraw_pos h hi).and hu

def density (F : Reduction) (i : ℕ) (u : ℝ) :=
  F.E.kᵢ i / F.E.pᵢ i * exp (F.E.kᵢ i * (u-1))

def ranked (F : Reduction) (i : ℕ) := uniform.withDensity fun u => ENNReal.ofReal (density F i u)

theorem density_mono (h : F.base) (hi : i ∈ F.labels) : Monotone (density F i) := by
  have hk := rate_pos h hi
  have hp := (success_mem h hi).1
  exact fun _ _ hab => mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub hab le_rfl) hk.le)) (by positivity)

theorem density_pos (h : F.base) (hi : i ∈ F.labels) (u : ℝ) : 0 < density F i u :=
  mul_pos (div_pos (rate_pos h hi) (success_mem h hi).1) (exp_pos _)

theorem ranked_mass (h : F.base) (hi : i ∈ F.labels) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ranked F i (Iic x) = ENNReal.ofReal
      ((exp (F.E.kᵢ i * (x-1)) - exp (-F.E.kᵢ i)) / F.E.pᵢ i) := by
  have hk := rate_pos h hi
  have hp := (success_mem h hi).1
  have hc : Continuous (density F i) := by unfold density; fun_prop
  rw [ranked,withDensity_apply _ measurableSet_Iic,uniform,
    Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioc_inter_Iic,inf_eq_right.mpr hx.2,
    ← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Ioc
      (Eventually.of_forall fun u => (density_pos h hi u).le), ← intervalIntegral.integral_of_le hx.1]
  unfold density
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun u => exp (F.E.kᵢ i*u)),
    intervalIntegral.integral_comp_mul_left exp hk.ne', integral_exp]
  congr 1
  simp only [smul_eq_mul,zero_sub,mul_neg,mul_one]
  field_simp

theorem weighted_logDraw (h : F.base) (hi : i ∈ F.labels) :
    (ranked F i).map (quantile (F.logDraw i)) = F.draw i := by
  have := logDraw_prob h hi
  have := draw_prob h hi
  have hac : ae (ranked F i) ≤ ae uniform := (withDensity_absolutelyContinuous _ _).ae_le
  symm
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply measurable_quantile measurableSet_Iic]
  by_cases hx : 0 ≤ x
  · have eq : quantile (F.logDraw i) ⁻¹' Iic x =ᵐ[ranked F i] Iic ((F.logDraw i).real (Iic x)) := by
      filter_upwards [hac ae_open] with u hu
      simpa [hx] using quantile_le (μ := F.logDraw i) (x := x) hu.2
    rw [measure_congr eq, ranked_mass h hi ⟨measureReal_nonneg,measureReal_le_one⟩,
      ← ofReal_measureReal (μ := F.draw i)]
    congr 1
    have hg := scale_pos h
    have hp := success_mem h hi
    have hk := rate_pos h hi
    let y := F.d + F.G*x
    have hy : 0 ≤ y := add_nonneg (d_pos h).le (mul_nonneg hg.le hx)
    have he : F.normalizeMark y = x := by
      rw [Reduction.normalizeMark,show y = F.d + F.G*x from rfl,add_sub_cancel_left,
        mul_div_cancel_left₀ _ hg.ne']
    have hh := draw_tail h hi hy
    have hl := logDraw_tail h hi hy
    rw [he] at hh hl
    have ht := (tail_mem h hi hy).2.trans_lt hp.2
    rw [← compl_Ioi,probReal_compl_eq_one_sub measurableSet_Ioi,
      probReal_compl_eq_one_sub measurableSet_Ioi,hh,hl,
      show F.E.kᵢ i * (1 - F.logTail i y / F.E.kᵢ i - 1) = -F.logTail i y by field_simp; ring,
      Reduction.logTail,neg_neg,exp_log (sub_pos.mpr ht),Normal.kᵢ,neg_neg,exp_log (sub_pos.mpr hp.2)]
    have hp' := hp.1
    field_simp
    ring
  · have hz : F.draw i (Iic x) = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [draw_pos h hi] with u hu using fun hh => hx (hu.le.trans hh)
    rw [hz]
    symm
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hac ae_open] with u hu using fun hh => hx ((quantile_le hu.2).mp hh).1


private theorem weighted_pair {x y a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (hx : x ≤ 0) (hxy : x+y ≤ 0) : a*x + b*y ≤ 0 := by
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hba) hx,
    mul_nonpos_of_nonneg_of_nonpos hb hxy]

private theorem by_swap {f : Pair → ℝ} (hf : Integrable f timeLaw)
    (hpoint : (fun a : Pair => f a + f a.swap) ≤ᵐ[timeLaw] 0) :
    (∫ a, f a ∂timeLaw) ≤ 0 := by
  have hsum := integral_nonpos_of_ae hpoint
  rw [integral_add hf (g := fun a : Pair => f a.swap) hf.swap, integral_prod_swap f] at hsum
  exact not_lt.mp fun ht => (add_pos ht ht).not_ge hsum

/-- It suffices to bound the sum of errors for both assignments, as
long as the error with the higher-probability assignment is nonpositive.
We use non-strict inequalities so that equal marks cause no exceptions. -/
theorem by_ranks (h : F.base) (hi : i ∈ F.labels) {H : ℝ} (hb : F.bounded (F.G*H))
    {D : Pair → ℝ} (hD : Integrable D (draws F i))
    (hpair : ∀ x ∈ Ioc (0:ℝ) H, ∀ y ∈ Ioc (0:ℝ) H, y ≤ x →
      D (x,y) ≤ 0 ∧ D (x,y) + D (y,x) ≤ 0) :
    (∫ xy, D xy ∂draws F i) ≤ 0 := by
  have := logDraw_prob h hi
  let Q := quantile (F.logDraw i)
  have hQ : Measurable Q := measurable_quantile
  have he : uniform.map Q = F.logDraw i :=
    map_quantile ((logDraw_pos h hi).mono fun _ ht => ht.le)
  have hut : ∀ᵐ u ∂uniform, Q u ∈ Ioc (0:ℝ) H := by
    apply (ae_map_iff hQ.aemeasurable measurableSet_Ioc).mp
    rw [he]; exact logDraw_bounded h hi hb
  let g := fun a : Pair => ENNReal.ofReal (density F i a.1)
  have hg : Measurable g := ((density_mono h hi).measurable.comp measurable_fst).ennreal_ofReal
  have ht : ∀ᵐ a ∂timeLaw, g a < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hem : draws F i = (timeLaw.withDensity g).map (Prod.map Q Q) := by
    have hh : (ranked F i).map Q = F.draw i := weighted_logDraw h hi
    rw [draws, ← hh, ← he, Measure.map_prod_map _ _ hQ hQ, ranked, prod_withDensity_left
      (density_mono h hi).measurable.ennreal_ofReal]
  rw [hem] at hD ⊢
  have hmm : Measurable (Prod.map Q Q) := hQ.prodMap hQ
  rw [integral_map hmm.aemeasurable hD.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hg ht]
  let f := fun a : Pair => (g a).toReal • D (Prod.map Q Q a)
  have hf : Integrable f timeLaw :=
    (integrable_withDensity_iff_integrable_smul' hg ht).mp
      ((integrable_map_measure hD.aestronglyMeasurable hmm.aemeasurable).mp hD)
  have hpoint : (fun a : Pair => f a + f a.swap) ≤ᵐ[timeLaw] 0 := by
    have hh := ae_open.and hut
    have hs (u v : ℝ) (hu : u ∈ Ioo (0:ℝ) 1 ∧ Q u ∈ Ioc (0:ℝ) H)
        (hv : v ∈ Ioo (0:ℝ) 1 ∧ Q v ∈ Ioc (0:ℝ) H) (hle : v ≤ u) :
        f (u,v) + f (v,u) ≤ 0 := by
      have hxy := hpair (Q u) hu.2 (Q v) hv.2
        (monotone_quantile hv.1.2 hu.1.2 hle)
      simp only [f,g,ENNReal.toReal_ofReal (density_pos h hi _).le,smul_eq_mul, Prod.map]
      exact weighted_pair (density_pos h hi _).le (density_mono h hi hle) hxy.1 hxy.2
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hh,
      Measure.quasiMeasurePreserving_snd.ae hh] with a ha hb'
    rcases le_total a.2 a.1 with hle | hle
    · exact hs _ _ ha hb' hle
    · rw [add_comm]
      exact hs _ _ hb' ha hle
  exact by_swap hf hpoint

end Sharp.Fixed.Loss
