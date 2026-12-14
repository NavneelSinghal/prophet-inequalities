module

public import ProphetSecretary.Proofs.Windows.Live
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! The integral defining κ in win.tex:463–489, differentiated with
respect to κ before inverting. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Profile

def safe (E : Fn) (k : ℝ) := 0 < k ∧ k * E 0 < 1

def J (y : ℝ) (E : Fn) (k : ℝ) := ∫ t in (0:ℝ)..y, k/(1-k*E t)
def D (y : ℝ) (E : Fn) (k : ℝ) := ∫ t in (0:ℝ)..y, 1/(1-k*E t)^2
def D₂ (y : ℝ) (E : Fn) (k : ℝ) := ∫ t in (0:ℝ)..y, 2*E t/(1-k*E t)^3

namespace Envelope
variable {y b k : ℝ} {E : Fn} (h : Envelope y b E)
include h

lemma zero : (0:ℝ) ∈ Icc 0 y := ⟨le_rfl,h.height.1.le⟩

lemma den (hk : safe E k) {t : ℝ} (ht : t ∈ Icc 0 y) : 0 < 1-k*E t :=
  sub_pos.mpr ((mul_le_mul_of_nonneg_left (h.anti h.zero ht ht.1) hk.1.le).trans_lt hk.2)

lemma safe_mono (hk : safe E k) {r : ℝ} (hr : 0 < r) (hrk : r ≤ k) : safe E r :=
  ⟨hr, (mul_le_mul_of_nonneg_right hrk (h.nonneg 0 h.zero)).trans_lt hk.2⟩

lemma int_J (hk : safe E k) : IntervalIntegrable (fun t => k/(1-k*E t)) volume 0 y := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le h.height.1.le]
  exact continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul h.cont))
    (fun _ ht => (h.den hk ht).ne')

lemma cont_D (hk : safe E k) :
    ContinuousOn (fun t => 1/(1-k*E t)^2) (Icc 0 y) :=
  continuousOn_const.div ((continuousOn_const.sub (continuousOn_const.mul h.cont)).pow _)
    (fun _ ht => pow_ne_zero _ (h.den hk ht).ne')

lemma int_D (hk : safe E k) : IntervalIntegrable (fun t => 1/(1-k*E t)^2) volume 0 y :=
  ((h.cont_D hk).mono (by rw [uIcc_of_le h.height.1.le])).intervalIntegrable

lemma int_D₂ (hk : safe E k) :
    IntervalIntegrable (fun t => 2*E t/(1-k*E t)^3) volume 0 y := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le h.height.1.le]
  exact (continuousOn_const.mul h.cont).div
    ((continuousOn_const.sub (continuousOn_const.mul h.cont)).pow _)
    (fun _ ht => pow_ne_zero _ (h.den hk ht).ne')

lemma local_bound (hk : safe E k) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ l in 𝓝 k, safe E l ∧ ∀ t ∈ Icc 0 y, c ≤ 1 - l*E t := by
  let c := (1-k*E 0)/2
  have hc : 0 < c := half_pos (sub_pos.mpr hk.2)
  have hc' : c < 1-k*E 0 := half_lt_self (sub_pos.mpr hk.2)
  refine ⟨c,hc,?_⟩
  have hf : Continuous (fun l => 1-l*E 0) := by fun_prop
  filter_upwards [eventually_gt_nhds hk.1, hf.continuousAt.eventually (lt_mem_nhds hc')]
    with l hl h'
  change c < 1-l*E 0 at h'
  exact ⟨⟨hl, sub_pos.mp (hc.trans h')⟩, fun t ht => h'.le.trans
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (h.anti h.zero ht ht.1) hl.le) _)⟩

lemma J_deriv (hk : safe E k) : HasDerivAt (J y E) (D y E k) k := by
  obtain ⟨c,hc,hs⟩ := h.local_bound hk
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun l t => l/(1-l*E t)) (F' := fun l t => 1/(1-l*E t)^2)
    (bound := fun _ => 1/c^2) (s := {l | safe E l ∧ ∀ t ∈ Icc 0 y, c ≤ 1-l*E t})
    hs ?_ (h.int_J hk) (intervalIntegrable_iff.mp (h.int_D hk)).aestronglyMeasurable
    ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hs] with l hl using (intervalIntegrable_iff.mp (h.int_J hl.1)).aestronglyMeasurable
  · rw [uIoc_of_le h.height.1.le]
    refine ae_of_all _ fun t ht l hl => ?_
    have he := hl.2 t (Ioc_subset_Icc_self ht)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hc.le he 2)
  · rw [uIoc_of_le h.height.1.le]
    refine ae_of_all _ fun t ht l hl => ?_
    have hd := (h.den hl.1 (Ioc_subset_Icc_self ht)).ne'
    convert (hasDerivAt_id' l).div
      (((hasDerivAt_id' l).mul_const (E t)).const_sub 1) hd using 1
    ring

lemma D_deriv (hk : safe E k) : HasDerivAt (D y E) (D₂ y E k) k := by
  obtain ⟨c,hc,hs⟩ := h.local_bound hk
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun l t => 1/(1-l*E t)^2) (F' := fun l t => 2*E t/(1-l*E t)^3)
    (bound := fun _ => 2/c^3) (s := {l | safe E l ∧ ∀ t ∈ Icc 0 y, c ≤ 1-l*E t})
    hs ?_ (h.int_D hk) (intervalIntegrable_iff.mp (h.int_D₂ hk)).aestronglyMeasurable
    ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hs] with l hl using (intervalIntegrable_iff.mp (h.int_D hl.1)).aestronglyMeasurable
  · rw [uIoc_of_le h.height.1.le]
    refine ae_of_all _ fun t ht l hl => ?_
    have ht' := Ioc_subset_Icc_self ht
    have he := hl.2 t ht'
    have hpos := h.nonneg t ht'
    have hu := (h.anti h.zero ht' ht'.1).trans h.top
    have hd := hc.trans_le he
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (div_le_div_of_nonneg_right (mul_le_of_le_one_right (by norm_num) hu)
      (by positivity)).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ hc.le he 3))
  · rw [uIoc_of_le h.height.1.le]
    refine ae_of_all _ fun t ht l hl => ?_
    have hd := (h.den hl.1 (Ioc_subset_Icc_self ht)).ne'
    convert (hasDerivAt_const l (1:ℝ)).div
      ((((hasDerivAt_id' l).mul_const (E t)).const_sub 1).pow 2) (pow_ne_zero 2 hd) using 1
    simp only [Pi.pow_apply]
    generalize 1-l*E t = a at *
    field_simp
    ring

end Envelope
end Sharp.Windows.Profile
