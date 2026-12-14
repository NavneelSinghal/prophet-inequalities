module

public import ProphetSecretary.Proofs.Windows.StripPotentialData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Quadratic comparisons in Node.check_shape. For the upper branch the
maximum is distributed before interpolation, leaving two concave quadratics
(one of which has zero quadratic coefficient). -/

@[expose] public section
noncomputable section
open Real Set
namespace Sharp.Windows.Strip.Potential

private theorem from_endpoints {u v t : ℝ} {f : ℝ → ℝ}
    (hu : 0 ≤ f u) (hv : 0 ≤ f v) (ht : t ∈ Icc u v)
    (C B D : ℝ) (hc : 0 ≤ C) (he : ∀ s, f s = D+B*s-C*s^2) : 0 ≤ f t := by
  rcases ht.1.eq_or_lt with rfl|hlt
  · exact hu
  have hw := sub_pos.mpr (hlt.trans_le ht.2)
  apply nonneg_of_mul_nonneg_right _ hw
  have hb := add_nonneg
    (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hu) (mul_nonneg (sub_nonneg.mpr ht.1) hv))
    (mul_nonneg (mul_nonneg hc hw.le)
      (mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)))
  rw [he u,he v] at hb
  rw [he t]
  linarith only [hb]

variable {y b M k H A r z : ℝ}

namespace Shape
variable (hs : Shape y b M k H A)
include hs

/-- Minimum of the quadratic difference over the interval of possible r. -/
theorem difference_nn (hr : r ∈ Icc y k) : 0 ≤ difference y M (b*y-M) k A r := by
  let c := b*y-M
  let f := difference y M c k A
  let d := (1-M)+A*c*y/2-(p y k+A*(y/2-k))*(1+c)
  have he (t : ℝ) : f t = f 0 - d*t + A*(1+c)*t^2/2 := by
    unfold f d difference
    ring
  change 0 ≤ f r
  rcases hs.A_nn.eq_or_lt with hA|hA
  · refine from_endpoints hs.left hs.right hr 0 (-d) (f 0) le_rfl ?_
    intro t
    rw [he t, ← hA]
    ring
  have hp := mul_pos hA (add_pos_of_pos_of_nonneg zero_lt_one hs.c_nn)
  let m := vertex y M c k A
  have hm : m * (A*(1+c)) = d := div_mul_cancel₀ _ hp.ne'
  have cmp (s : ℝ) (h : 0 ≤ f s) (h' : 0 ≤ (r-s)*(r+s-2*m)) : 0 ≤ f r := by
    have e : f r = f s + A*(1+c)*((r-s)*(r+s-2*m))/2 := by
      rw [he r, he s, ← hm]
      ring
    rw [e]
    exact add_nonneg h (div_nonneg (mul_nonneg hp.le h') (by norm_num))
  rcases lt_or_ge y m with h₁|h₁
  · rcases lt_or_ge m k with h₂|h₂
    · exact cmp m (hs.middle hA ⟨h₁,h₂⟩) (by nlinarith only [sq_nonneg (r-m)])
    · exact cmp k hs.right (mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr hr.2) (by linarith only [hr.2,h₂]))
  · exact cmp y hs.left (mul_nonneg (sub_nonneg.mpr hr.1) (by linarith only [hr.1,h₁]))

theorem early (hr : r ∈ Icc y k) (hz : 0 ≤ z) (hq : y ≤ r-z) :
    (r-y-M*z)/(r+(b*y-M)*z) ≤ p y k + A*(r-k-z/2) := by
  let c := b*y-M
  let f (s : ℝ) := (p y k + A*(r-k-s/2))*(r+c*s) - (r-y-M*s)
  have hp := hs.y_pos.trans_le hr.1
  have hk := hs.k_pos
  have h0 : 0 ≤ f 0 := by
    have h₁ := mul_le_mul_of_nonpos_right hs.A_le
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.2) hp.le)
    have h₂ : (p y k + y/k^2*(r-k))*r - (r-y) = y/k^2*(r-k)^2 := by
      unfold p
      field_simp
      ring
    have h₃ := mul_nonneg (div_nonneg hs.y_pos.le (sq_nonneg k)) (sq_nonneg (r-k))
    unfold f
    linarith only [h₁,h₂,h₃]
  have h1 : 0 ≤ f (r-y) := by
    convert hs.difference_nn hr using 1
    unfold f c difference
    ring
  apply (div_le_iff₀ (add_pos_of_pos_of_nonneg hp (mul_nonneg hs.c_nn hz))).mpr
  apply sub_nonneg.mp
  change 0 ≤ f z
  refine from_endpoints h0 h1 ⟨hz,by linarith only [hq]⟩ (A*c/2)
    ((p y k+A*(r-k))*c+M-A*r/2) (f 0)
    (div_nonneg (mul_nonneg hs.A_nn hs.c_nn) (by norm_num)) ?_
  intro s
  unfold f
  ring

theorem late_test (hk : k < 1) (hr : r ∈ Icc k 1) :
    tailTest y b (b*y-M) k A r := by
  let c := b*y-M
  let f (t : ℝ) := 2*y*(b*t-c) - t*(t+c*(t-y))*A
  let g (t : ℝ) := 2*y*(b*t-c) - (t+c*(t-y))*(y/k)
  have he (t : ℝ) (ht : k ≤ t) : tailTest y b c k A t ↔ 0 ≤ f t ∧ 0 ≤ g t := by
    have ht' := hs.k_pos.trans_le ht
    have hm := mul_nonneg ht'.le
      (add_nonneg ht'.le (mul_nonneg hs.c_nn (sub_nonneg.mpr (hs.yk.le.trans ht))))
    have he' : t*(t+c*(t-y))*(y/(t*k)) = (t+c*(t-y))*(y/k) := by
      have := hs.k_pos
      field_simp
    rw [tailTest, mul_max_of_nonneg _ _ hm, max_le_iff, he']
    exact and_congr sub_nonneg.symm sub_nonneg.symm
  obtain ⟨hl,hu⟩ := hs.late hk
  obtain ⟨hlf,hlg⟩ := (he k le_rfl).mp hl
  obtain ⟨huf,hug⟩ := (he 1 hk.le).mp hu
  apply (he r hr.1).mpr
  constructor
  · refine from_endpoints hlf huf hr (A*(1+c)) (2*y*b+c*y*A) (f 0)
      (mul_nonneg hs.A_nn (add_nonneg zero_le_one hs.c_nn)) ?_
    intro t
    unfold f
    ring
  · refine from_endpoints hlg hug hr 0 (2*y*b-(1+c)*(y/k)) (g 0) le_rfl ?_
    intro t
    unfold g
    ring

theorem late_bound (hk : k < 1) (hr : r ∈ Icc k 1) (hz : 0 ≤ z) (hq : y ≤ r-z) :
    (r-y-M*z)/(r+(b*y-M)*z) ≤ 1-y/r - max A (y/(r*k))*z/2 := by
  let c := b*y-M
  let C := max A (y/(r*k))
  have hp := hs.k_pos.trans_le hr.1
  have hn : 0 ≤ C := hs.A_nn.trans (le_max_left _ _)
  have hd := add_pos_of_pos_of_nonneg hp (mul_nonneg hs.c_nn hz)
  have he : r*(r+c*z)*C ≤ 2*y*(b*r-c) :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_right
        (mul_le_mul_of_nonneg_left (by linarith only [hq] : z ≤ r-y) hs.c_nn) r)
        hp.le) hn).trans (hs.late_test hk hr)
  apply (div_le_iff₀ hd).mpr
  have hid : (1-y/r-C*z/2)*(r+c*z)-(r-y-M*z) =
      (2*y*(b*r-c)-r*(r+c*z)*C)*z/(2*r) := by
    unfold c
    field_simp
    ring
  exact sub_nonneg.mp (hid.ge.trans' (div_nonneg (mul_nonneg (sub_nonneg.mpr he) hz)
    (mul_nonneg (by norm_num) hp.le)))

end Shape
end Sharp.Windows.Strip.Potential
