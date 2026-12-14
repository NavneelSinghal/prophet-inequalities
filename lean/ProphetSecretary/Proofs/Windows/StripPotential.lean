module

public import ProphetSecretary.Proofs.Windows.StripPotentialTests
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Initial window polygons, WINDOW_METHOD.md §1. The loss of slope over
a step ending above k is at most the larger of the two bounds from the
quadratic and logarithmic pieces. The resulting secant estimate applies
even to steps crossing k. -/

@[expose] public section
noncomputable section
open Real Set
namespace Sharp.Windows.Strip.Potential
namespace Shape

variable {y b M k H A r z t edge : ℝ} (hs : Shape y b M k H A)
include hs

theorem slope_mono : MonotoneOn (slope y k A) (Ici y) := by
  intro t ht r hr htr
  by_cases hu : r ≤ k
  · rw [slope, slope, ite_eq_left hu, ite_eq_left (htr.trans hu)]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right htr k) hs.A_nn) _
  rw [slope, slope, ite_eq_right hu]
  split
  next h =>
    have hp := div_le_div_of_nonneg_left hs.y_pos.le hs.k_pos (le_of_not_ge hu)
    unfold p
    linarith only [hp,mul_nonpos_of_nonneg_of_nonpos hs.A_nn (sub_nonpos.mpr h)]
  next =>
    exact sub_le_sub_left (div_le_div_of_nonneg_left hs.y_pos.le
      (hs.y_pos.trans_le ht) htr) _

theorem slope_mem (hr : y ≤ r) : slope y k A r ∈ Icc (0:ℝ) 1 := by
  constructor
  · apply le_trans _ (hs.slope_mono (mem_Ici.mpr le_rfl) hr hr)
    rw [slope,ite_eq_left hs.yk.le]
    apply nonneg_of_mul_nonneg_left _ hs.y_pos
    have h := hs.left
    unfold difference at h
    linarith only [h]
  rw [slope]
  split
  next hu =>
    unfold p
    linarith only [div_nonneg hs.y_pos.le hs.k_pos.le,
      mul_nonpos_of_nonneg_of_nonpos hs.A_nn (sub_nonpos.mpr hu)]
  next => exact sub_le_self _ (div_nonneg hs.y_pos.le (hs.y_pos.le.trans hr))

theorem continuous : ContinuousOn (P y k H A) (Ici y) :=
  fun _ ht => (hs.deriv ht).continuousWithinAt

theorem deriv_at (hr : y < r) : HasDerivAt (P y k H A) (slope y k A r) r :=
  (hs.deriv hr.le).hasDerivAt (Ici_mem_nhds hr)

theorem convex : ConvexOn ℝ (Ici y) (P y k H A) := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ici _) hs.continuous ?_ ?_ <;> rw [interior_Ici]
  · exact fun _ ht => (hs.deriv_at ht).differentiableAt.differentiableWithinAt
  intro t ht r hr htr
  rw [(hs.deriv_at ht).deriv,(hs.deriv_at hr).deriv]
  exact hs.slope_mono (le_of_lt ht) (le_of_lt hr) htr

theorem tangent (ht : y ≤ t) (hr : y ≤ r) :
    P y k H A t + slope y k A t*(r-t) ≤ P y k H A r := by
  rcases lt_trichotomy t r with h|rfl|h
  · have hh := hs.convex.le_slope_of_hasDerivWithinAt ht hr h (hs.deriv ht)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hh
    linarith only [hh]
  · simp
  · have hh := hs.convex.slope_le_of_hasDerivWithinAt hr ht h (hs.deriv ht)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hh
    linarith only [hh]

theorem nonneg (r : ℝ) : 0 ≤ P y k H A r := by
  rcases lt_or_ge r y with hr|hr
  · simp [P,hr]
  have hh := hs.tangent le_rfl hr
  rw [P_quad le_rfl hs.yk.le] at hh
  exact (add_nonneg hs.start (mul_nonneg (hs.slope_mem le_rfl).1 (sub_nonneg.mpr hr))).trans hh

theorem mono : Monotone (P y k H A) := by
  intro t r htr
  rcases lt_or_ge t y with ht|ht
  · rw [P,ite_eq_left ht]
    exact hs.nonneg r
  exact (le_add_of_nonneg_right
    (mul_nonneg (hs.slope_mem ht).1 (sub_nonneg.mpr htr))).trans (hs.tangent ht (ht.trans htr))

theorem slope_lower (hr : k ≤ r) (ht : t ∈ Icc y r) :
    1-y/r - max A (y/(r*k))*(r-t) ≤ slope y k A t := by
  let C := max A (y/(r*k))
  have hk := hs.k_pos
  have hp := hk.trans_le hr
  have hlog (u : ℝ) (hu : k ≤ u) (hu' : u ≤ r) :
      1-y/r - C*(r-u) ≤ 1-y/u := by
    have hu0 := hk.trans_le hu
    have he : 1-y/r - (y/(r*u))*(r-u) = 1-y/u := by
      field_simp
      ring
    have hc : y/(r*u) ≤ C := (div_le_div_of_nonneg_left hs.y_pos.le
      (mul_pos hp hk) (mul_le_mul_of_nonneg_left hu hp.le)).trans (le_max_right _ _)
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hu')) _).trans_eq he
  rw [slope]
  split
  next h =>
    have hh := mul_le_mul_of_nonneg_right (show A ≤ C from le_max_left _ _)
      (sub_nonneg.mpr h)
    change 1-y/r - C*(r-t) ≤ (1-y/k)+A*(t-k)
    linarith only [hh,hlog k le_rfl hr]
  next h => exact hlog t (le_of_not_ge h) ht.2

private theorem late_secant (hr : k ≤ r) (hz : 0 ≤ z) (hq : y ≤ r-z) :
    z * (1-y/r - max A (y/(r*k))*z/2) ≤ P y k H A r - P y k H A (r-z) := by
  let C := max A (y/(r*k))
  let f (t : ℝ) := P y k H A t - ((1-y/r)*(t-r) + C*(t-r)^2/2)
  have hc : ContinuousOn f (Icc (r-z) r) := by
    unfold f
    exact ContinuousOn.sub (hs.continuous.mono (fun _ ht => hq.trans ht.1)) (by fun_prop)
  have hd (t) (ht : t ∈ Ioo (r-z) r) :
      HasDerivAt f (slope y k A t - (1-y/r - C*(r-t))) t := by
    have d := (hasDerivAt_id' t).sub_const r
    convert (hs.deriv_at (hq.trans_lt ht.1)).sub
      ((d.const_mul (1-y/r)).add (((d.pow 2).const_mul C).div_const 2)) using 1
    norm_num
    ring
  have hm : MonotoneOn f (Icc (r-z) r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc ..) hc ?_ ?_ <;> rw [interior_Icc]
    · exact fun _ ht => (hd _ ht).differentiableAt.differentiableWithinAt
    intro t ht
    rw [(hd t ht).deriv]
    exact sub_nonneg.mpr (hs.slope_lower hr ⟨hq.trans ht.1.le,ht.2.le⟩)
  have ht := sub_le_self r hz
  have hw := hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  unfold f C at hw
  linarith only [hw]

theorem secant (hz : 0 ≤ z) (hu : r ≤ 1) (hq : y ≤ r-z)
    (he : edge ≤ (r-y-M*z)/(r+(b*y-M)*z)) :
    z*edge ≤ P y k H A r - P y k H A (r-z) := by
  have hqr := sub_le_self r hz
  rcases le_or_gt r k with hr|hr
  · have hy := hq.trans hqr
    have hd := hs.early ⟨hy,hr⟩ hz hq
    refine (mul_le_mul_of_nonneg_left (he.trans hd) hz).trans_eq ?_
    rw [P_quad hy hr,P_quad hq (hqr.trans hr),quad,quad]
    ring
  · have hd := hs.late_bound (hr.trans_le hu) ⟨hr.le,hu⟩ hz hq
    exact (mul_le_mul_of_nonneg_left (he.trans hd) hz).trans (hs.late_secant hr.le hz hq)

end Shape
end Sharp.Windows.Strip.Potential
