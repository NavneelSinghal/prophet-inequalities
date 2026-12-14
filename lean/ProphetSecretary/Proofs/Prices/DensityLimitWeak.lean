module

public import ProphetSecretary.Proofs.Prices.Approx
import all ProphetSecretary.Proofs.Prices.ApproxXi
public import ProphetSecretary.Proofs.Prices.DensityLimitIntegral
public import ProphetSecretary.Proofs.Prices.AreaLip
import Mathlib.Tactic.Linarith

/-! Pass interval bounds to the original law via continuous upper
and lower approximations to the cutoff indicators, ran.tex:717–730. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Density
open Game

variable {E : Normal} {G : Game} {x y : ℝ} {f g : ℝ → ℝ}

private def test (E : Normal) (G : Game) (f : ℝ → ℝ) (z : Sample × ℝ) :=
  Approx.test E f (Approx.pair G (max 0 (min 1 z.2)) z.1)

private theorem test_int (h : E.valid) (hG : Approx.Ready E G)
    (hf : Measurable f) (hf' : ∀ x, f x ∈ Icc 0 1) :
    Integrable (test E G f) (G.sample.prod uniform) := by
  have := sample_prob hG.bound
  have hm : Measurable (Approx.test E f) :=
    (measurable_const.div measurable_snd).mul (hf.comp measurable_fst)
  refine Integrable.of_bound (hm.comp (Approx.pair_meas hG)).aestronglyMeasurable 1 ?_
  exact .of_forall fun z => Approx.test_bound h (fun x => by
    rw [abs_of_nonneg (hf' x).1]; exact (hf' x).2)
    (Approx.pair_mem hG ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩ z.1)

private theorem xi_eq (h : E.valid) (hG : Approx.Ready E G)
    (hf : Measurable f) (hf' : ∀ x, f x ∈ Icc 0 1) :
    xi G E.q f = ∫ z, test E G f z ∂G.sample.prod uniform := by
  have := sample_prob hG.bound
  rw [integral_prod _ (test_int h hG hf hf')]
  apply integral_congr_ae
  filter_upwards with w
  rw [intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [test,Approx.test,Approx.pair,min_eq_right ht.2,max_eq_right ht.1.le]

private theorem xi_mono (h : E.valid) (hG : Approx.Ready E G)
    (hf : Measurable f) (hf' : ∀ x, f x ∈ Icc 0 1)
    (hg : Measurable g) (hg' : ∀ x, g x ∈ Icc 0 1) (hle : ∀ x, f x ≤ g x) :
    xi G E.q f ≤ xi G E.q g := by
  rw [xi_eq h hG hf hf',xi_eq h hG hg hg']
  refine integral_mono (test_int h hG hf hf') (test_int h hG hg hg') ?_
  intro z
  have hp := Approx.pair_mem hG
    (show max 0 (min 1 z.2) ∈ Icc (0:ℝ) 1 from
      ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩) z.1
  have hq := (Area.q_range h).1.le
  exact mul_le_mul_of_nonneg_left (hle _) (div_nonneg hq (hq.trans hp.2.1))

private theorem ind_meas (x : ℝ) : Measurable (fun z => ind (z ≤ x)) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

private theorem ind_unit (x z : ℝ) : ind (z ≤ x) ∈ Icc (0:ℝ) 1 := by
  unfold ind
  split <;> simp

private theorem cdf_mono (h : E.valid) (hG : Approx.Ready E G) :
    Monotone (xiCDF G E.q) := by
  intro x y hxy
  refine xi_mono h hG (ind_meas x) (ind_unit x) (ind_meas y) (ind_unit y) fun z => ?_
  by_cases hz : z ≤ x
  · simp [ind,hz,hz.trans hxy]
  rw [ind,ite_eq_right hz]
  exact (ind_unit y z).1

private def smooth (x y z : ℝ) := max 0 (min 1 ((y-z)/(y-x)))

private theorem smooth_cont (x y : ℝ) : Continuous (smooth x y) :=
  continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id).div_const _))

private theorem smooth_unit (x y z : ℝ) : smooth x y z ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

private theorem smooth_sandwich (h : E.valid) (hG : Approx.Ready E G) (hxy : x < y) :
    xi G E.q (smooth x y) ∈ Icc (xiCDF G E.q x) (xiCDF G E.q y) := by
  have hp := sub_pos.mpr hxy
  constructor
  · refine xi_mono h hG (ind_meas x) (ind_unit x) (smooth_cont x y).measurable
      (smooth_unit x y) fun z => ?_
    unfold ind
    split
    next hz =>
      exact le_max_of_le_right (le_min le_rfl ((one_le_div hp).mpr (sub_le_sub_left hz y)))
    exact (smooth_unit x y z).1
  refine xi_mono h hG (smooth_cont x y).measurable (smooth_unit x y)
      (ind_meas y) (ind_unit y) fun z => ?_
  unfold ind
  split
  · exact (smooth_unit x y z).2
  next hz =>
    exact max_le le_rfl (min_le_of_right_le
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hz)) hp.le))

theorem mass_enlarged (h : E.valid) (hb : E.d < top E)
    (hi : IntervalIntegrable f volume E.d (top E))
    (hfinite : ∀ᶠ n in atTop, ∀ᵐ u ∂volume.restrict (Ioo E.d (top E)),
      f u ≤ deriv (xiCDF (approx E n) E.q) u)
    (hx : x ∈ Ioo E.d (top E)) (hy : y ∈ Ioo E.d (top E))
    (hxy : x < y) {a b : ℝ} (ha : a < x) (hb' : y < b) :
    (∫ u in x..y, f u) ≤ xiCDF E.ordinary E.q b - xiCDF E.ordinary E.q a := by
  obtain ⟨hm,_,hl⟩ := price_approximation_verified E h hb
  have hs (r t : ℝ) := hl (smooth r t) (smooth_cont r t)
    ⟨1,fun u => by rw [abs_of_nonneg (smooth_unit r t u).1]; exact (smooth_unit r t u).2⟩
  refine le_trans (b := xi E.ordinary E.q (smooth y b) - xi E.ordinary E.q (smooth a x))
    (ge_of_tendsto ((hs y b).sub (hs a x)) ?_) (sub_le_sub
      (smooth_sandwich h (Approx.original h) hb').2 (smooth_sandwich h (Approx.original h) ha).1)
  filter_upwards [hfinite,eventually_ge_atTop 1] with n hn hn'
  have hg := Approx.finite h hn' (hm n hn')
  exact (derivative_mass (cdf_mono h hg) hx hy hxy.le hi hn).trans
    (sub_le_sub (smooth_sandwich h hg hb').1 (smooth_sandwich h hg ha).2)


theorem transfer_of_survival (h : E.valid) (hb : E.d < top E)
    {s : ℝ → ℝ} (hs : (data E).lowerTime s)
    (hfinite : ∀ᶠ n in atTop, ∀ᵐ x ∂volume.restrict (Ioo E.d (top E)),
      (data E).density s x ≤ deriv (xiCDF (approx E n) E.q) x)
    (hdom : ∀ {x y : ℝ}, 0 < x → x < y →
      xiCDF E.ordinary E.q y - xiCDF E.ordinary E.q x ≤ E.G.R 1 y - E.G.R 1 x) :
    ∀ᵐ x ∂volume.restrict (Ioo E.d (top E)), (data E).density s x ≤ deriv (E.G.R 1) x := by
  have hi := density_integrable h hs
  refine derivative_from_mass (Area.R_mono h) hb hi ?_
  intro x hx y hy hxy
  have hx' := (Area.d_pos h).trans hx.1
  have hT := Movement.T₀_pos E.rate
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  let r := min (x/2) (T₀ E.rate * ε / 2)
  have hr : 0 < r := lt_min (half_pos hx') (half_pos (mul_pos hT hε))
  have hr' : 0 < x-r := sub_pos.mpr ((min_le_left _ _).trans_lt (half_lt_self hx'))
  have ha : x-r < x := sub_lt_self _ hr
  have hc : y < y+r := lt_add_of_pos_right _ hr
  refine (mass_enlarged h hb hi hfinite hx hy hxy ha hc).trans
    ((hdom hr' (ha.trans (hxy.trans hc))).trans ?_)
  apply le_of_mul_le_mul_left _ hT
  have h₁ := Area.lip_R h hr'.le ha.le
  have h₂ := Area.lip_R h (hx'.trans hxy).le hc.le
  have h₃ : r ≤ T₀ E.rate * ε / 2 := min_le_right _ _
  linarith only [h₁,h₂,h₃]

end Sharp.Prices.Density
