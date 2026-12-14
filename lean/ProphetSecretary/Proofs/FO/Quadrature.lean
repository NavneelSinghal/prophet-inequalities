module

public import ProphetSecretary.Proofs.FO.RootAnalysis
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
Quadrature in free-order/paper/free-order.tex, lines 1912–1922. We change
variables to u = exp(−r). Pairing each point of a cell with its reflection
about the midpoint proves both bounds, including on the cell starting at zero.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology

namespace Sharp.FO.Quad

/-- Extend the density continuously beyond [0,1] for the substitution rule. -/
def density (g u : ℝ) := g / (1-g+g*max (u-u*log u) 0)

lemma density_eq {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (g : ℝ) :
    density g u = g / (1-g+g*(u-u*log u)) := by
  rw [density, max_eq_left (sub_nonneg.mpr ((Real.mul_log_nonpos hu.1 hu.2).trans hu.1))]

lemma density_cont {g : ℝ} (hg : g ∈ Ioo (0:ℝ) 1) : Continuous (density g) := by
  unfold density
  refine continuous_const.div (continuous_const.add
    (continuous_const.mul ((continuous_id.sub continuous_mul_log).max continuous_const))) ?_
  exact fun _ => (add_pos_of_pos_of_nonneg (sub_pos.mpr hg.2)
    (mul_nonneg hg.1.le (le_max_right _ _))).ne'

lemma J_eq {g : ℝ} (hg : g ∈ Ioo (0:ℝ) 1) : J g = ∫ u in (0:ℝ)..1, density g u := by
  let F := fun t => ∫ u in (0:ℝ)..t, density g u
  have hd (t : ℝ) : HasDerivAt F (density g t) t :=
    intervalIntegral.integral_hasDerivAt_right ((density_cont hg).intervalIntegrable _ _)
      (density_cont hg).stronglyMeasurable.stronglyMeasurableAtFilter (density_cont hg).continuousAt
  have h (r : ℝ) (hr : r ∈ Ici (0:ℝ)) :
      HasDerivAt (fun x => -F (exp (-x))) (Cert.f g r) r := by
    have hu : exp (-r) ∈ Icc (0:ℝ) 1 :=
      ⟨(exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)⟩
    convert ((hd (exp (-r))).comp r (hasDerivAt_id' r).neg.exp).neg using 1
    · rfl
    simp only [Pi.neg_apply]
    rw [density_eq hu, log_exp]
    unfold Cert.f kernelP t₀
    ring
  have hf : Tendsto (fun r => -F (exp (-r))) atTop (𝓝 (-F 0)) :=
    ((hd 0).continuousAt.tendsto.comp tendsto_exp_neg_atTop_nhds_zero).neg
  have hi := integral_Ioi_of_hasDerivAt_of_tendsto' h (Cert.f_int hg) hf
  simpa [F, J, Cert.f] using hi

lemma reciprocal_convex {g x y a b : ℝ} (hg : 0 < g) (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 1) :
    g / (a*x + b*y) ≤ a*(g/x) + b*(g/y) := by
  have hp : 0 < a*x + b*y := by
    rcases ha.eq_or_lt with h' | h'
    · rw [← h', zero_mul, zero_add, show b = 1 by linarith, one_mul]
      exact hy
    · exact add_pos_of_pos_of_nonneg (mul_pos h' hx) (mul_nonneg hb hy.le)
  field_simp
  nlinarith [show 0 ≤ g*a*b*(x-y)^2 by positivity,
    show g*x*y*(a+b)^2 = g*x*y by rw [h]; ring]

lemma density_convex {g : ℝ} (hg : g ∈ Ioo (0:ℝ) 1) :
    ConvexOn ℝ (Icc (0:ℝ) 1) (density g) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb h
  have hm := (convex_Icc (0:ℝ) 1) hx hy ha hb h
  have hc := convexOn_mul_log.2 (mem_Ici.mpr hx.1) (mem_Ici.mpr hy.1) ha hb h
  rw [density_eq hx, density_eq hy, density_eq hm]
  simp only [smul_eq_mul] at hc ⊢
  have hd {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : 0 < 1-g+g*(u-u*log u) :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr hg.2) (mul_nonneg hg.1.le
      (sub_nonneg.mpr ((Real.mul_log_nonpos hu.1 hu.2).trans hu.1)))
  apply le_trans _ (reciprocal_convex hg.1 (hd hx) (hd hy) ha hb h)
  apply div_le_div_of_nonneg_left hg.1.le
  · have hx' := hd hx
    have hy' := hd hy
    by_cases h' : a = 0
    · simp [h', show b = 1 by linarith, hy']
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm h')) hx')
        (mul_nonneg hb hy'.le)
  · linarith [mul_le_mul_of_nonneg_left hc hg.1.le,
      show (a+b)*(1-g) = 1-g by rw [h, one_mul]]

lemma reflected {a b x : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hab : a < b) (hx : x ∈ Icc a b) {p : ℝ → ℝ} (hp : ConvexOn ℝ (Icc (0:ℝ) 1) p) :
    p x + p (a+b-x) ∈ Icc (2*p ((a+b)/2)) (p a+p b) := by
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
  have hy : a+b-x ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith [ha.1, hx.2], by linarith [hb.2, hx.1]⟩
  constructor
  · have h := hp.2 hx' hy (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)
    simp only [smul_eq_mul] at h
    rw [show 1/2*x + 1/2*(a+b-x) = (a+b)/2 by ring] at h
    linarith
  · let u := (b-x)/(b-a)
    let v := (x-a)/(b-a)
    have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hab.le)
    have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hab.le)
    have hd := (sub_pos.mpr hab).ne'
    have he : u+v = 1 := by unfold u v; field_simp; ring
    have h₁ := hp.2 ha hb hu hv he
    have h₂ := hp.2 hb ha hu hv he
    simp only [smul_eq_mul] at h₁ h₂
    rw [show u*a+v*b=x by unfold u v; field_simp; ring] at h₁
    rw [show u*b+v*a=a+b-x by unfold u v; field_simp; ring] at h₂
    linarith [show (u+v)*(p a+p b) = p a+p b by rw [he, one_mul]]

lemma cell {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hab : a < b) {p : ℝ → ℝ} (hp : ConvexOn ℝ (Icc (0:ℝ) 1) p) (hc : Continuous p) :
    (2 * ∫ x in a..b, p x) ∈ Icc ((b-a)*(2*p ((a+b)/2))) ((b-a)*(p a+p b)) := by
  have hi := hc.intervalIntegrable a b (μ := volume)
  have hj : IntervalIntegrable (fun x => p (a+b-x)) volume a b :=
    (show Continuous (fun x => p (a+b-x)) by fun_prop).intervalIntegrable _ _
  have h₁ := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
    (hi.add hj) (fun x hx => (reflected ha hb hab hx hp).1)
  have h₂ := intervalIntegral.integral_mono_on hab.le (hi.add hj) intervalIntegrable_const
    (fun x hx => (reflected ha hb hab hx hp).2)
  simp only [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_add hi hj,
    intervalIntegral.integral_comp_sub_left, add_sub_cancel_right, add_sub_cancel_left] at h₁ h₂
  rw [two_mul (∫ x in a..b, p x)]
  exact ⟨h₁,h₂⟩

theorem quadrature {g : ℝ} (hg : g ∈ Ioo (0:ℝ) 1) {n : ℕ} (hn : 0 < n) :
    (∑ i ∈ Finset.range n, density g ((2*(i:ℝ)+1)/(2*n))) ≤ (n:ℝ)*J g ∧
      2*(n:ℝ)*J g ≤ ∑ i ∈ Finset.range n, (density g ((i:ℝ)/n) + density g ((i+1:ℝ)/n)) := by
  let a := fun i : ℕ => (i:ℝ)/n
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have hm (i : ℕ) (hi : i ≤ n) : a i ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold a; positivity, (div_le_one hnr).mpr (by exact_mod_cast hi)⟩
  have hc (i : ℕ) (hi : i ∈ Finset.range n) :
      let r := ∫ u in a i..a (i+1), density g u
      density g ((2*(i:ℝ)+1)/(2*n)) ≤ (n:ℝ)*r ∧
      2*(n:ℝ)*r ≤ density g ((i:ℝ)/n) + density g ((i+1:ℝ)/n) := by
    have hi' := Finset.mem_range.mp hi
    have h := cell (hm i hi'.le) (hm (i+1) hi')
      (div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self i) hnr)
      (density_convex hg) (density_cont hg)
    rw [mem_Icc, show a (i+1)-a i = 1/(n:ℝ) by unfold a; push_cast; ring,
      show (a i+a (i+1))/2 = (2*(i:ℝ)+1)/(2*n) by unfold a; push_cast; ring] at h
    have hl := h.1
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hnr] at hl
    have hu := h.2
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hnr] at hu
    dsimp
    constructor
    · linarith
    · change _ ≤ density g (a i) + density g ((i+1:ℝ)/n)
      have e : a (i+1) = ((i:ℝ)+1)/n := by simp [a]
      rw [← e]
      linarith
  have hs := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := n)
    (μ := volume) (fun _ _ => (density_cont hg).intervalIntegrable _ _)
  rw [show a 0 = 0 by simp [a], show a n = 1 by exact div_self hnr.ne', ← J_eq hg] at hs
  rw [← hs, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i hi => (hc i hi).1, Finset.sum_le_sum fun i hi => (hc i hi).2⟩

end Sharp.FO.Quad
