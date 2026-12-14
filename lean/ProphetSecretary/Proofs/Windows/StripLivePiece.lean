module

public import ProphetSecretary.Proofs.Windows.StripLivePieceTangent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Initial polygons, Node.verify_piece in tools/window_initial.py.
One lower line for J gives a minimum at the largest possible x. With two
lines the minimum occurs at their intersection, unless the first line
already suffices for every nonnegative x. The estimates at both endpoints
are required for the same supporting time t. -/

@[expose] public section
noncomputable section
open Real Set
namespace Sharp.Windows.Strip.Potential
open Profile

variable {y b M k H A r t E l h a d aa dd v u : ℝ} {F : Fn}

private theorem affine_nonneg {f : Fn} (hr : r ∈ Icc l h)
    (htest : 0 ≤ min (f l) (f h)) (m : ℝ) (he : ∀ s, f s = f 0 + m*s) : 0 ≤ f r := by
  obtain ⟨hl,hh⟩ := le_min_iff.mp htest
  rw [he l] at hl
  rw [he h] at hh
  rw [he r]
  rcases le_total 0 m with hm|hm
  · exact hl.trans (add_le_add_right (mul_le_mul_of_nonneg_left hr.1 hm) _)
  · exact hh.trans (add_le_add_right (mul_le_mul_of_nonpos_left hr.2 hm) _)

theorem oneTest_nonneg (hr : r ∈ Icc l h) {s : ℝ}
    (htest : 0 ≤ min (oneTest b t v s E a d l) (oneTest b t v s E a d h)) :
    0 ≤ oneTest b t v s E a d r := by
  refine affine_nonneg hr htest (s+a*E*b*s-1) ?_
  intro w
  unfold oneTest
  ring

theorem twoTest_nonneg (hr : r ∈ Icc l h) {s : ℝ}
    (htest : 0 ≤ min (twoTest b t v s E a d u l) (twoTest b t v s E a d u h)) :
    0 ≤ twoTest b t v s E a d u r := by
  refine affine_nonneg hr htest (s-u*(1-b*s*t)/E) ?_
  intro w
  unfold twoTest
  ring

namespace Shape
variable (hs : Shape y b M k H A)
include hs

theorem safe_none (hl : y ≤ l) (hh : h ≤ 1) (hr : r ∈ Icc l h)
    (hline : Line y F y 0) (hQ : Q y b k H A h ≤ y) :
    Safe y b k H A F r := by
  intro x hx _ hxF
  have hw := (hs.Q_mono ⟨hl.trans hr.1,hr.2.trans hh⟩
    ⟨hl.trans (hr.1.trans hr.2),hh⟩ hr.2).trans hQ
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hw hx.le).trans
    ((show y*x ≤ J y F x by simpa using hline.2 x hx.le hxF).trans
      (le_add_of_nonneg_left (hs.nonneg r)))

theorem safe_one (hl : y ≤ l) (hh : h ≤ 1) (hr : r ∈ Icc l h)
    (hline : Line y F a d) (hQ : a ≤ Q y b k H A l)
    (ht : t ∈ Icc l h) (hv : v ≤ P y k H A t)
    (_he : 0 < E) (he' : E ≤ exp (b*P y k H A t))
    (htest : 0 ≤ min (oneTest b t v (slope y k A t) E a d l)
      (oneTest b t v (slope y k A t) E a d h)) :
    Safe y b k H A F r := by
  have ht' : t ∈ Icc y 1 := ⟨hl.trans ht.1,ht.2.trans hh⟩
  have hr' : r ∈ Icc y 1 := ⟨hl.trans hr.1,hr.2.trans hh⟩
  have hw := hQ.trans (hs.Q_mono ⟨hl,hr.1.trans hr'.2⟩ hr' hr.1)
  have he := mul_le_mul_of_nonneg_left (hs.exp_tangent ht' hr'.1 he') hline.1
  have hp := hs.tangent ht'.1 hr'.1
  have htest' := oneTest_nonneg hr htest
  unfold oneTest at htest'
  have hu : r ≤ P y k H A r + a*exp (b*P y k H A r)-d := by
    linarith only [hv,he,hp,htest']
  intro x hx hxe hxF
  have hcmp := mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hxe)
  linarith only [hcmp,hu,Q_exp y b k H A r,hline.2 x hx.le hxF]

theorem safe_two (hl : y ≤ l) (hh : h ≤ 1) (hr : r ∈ Icc l h)
    (hline : Line y F a d) (hline' : Line y F aa dd)
    (hQ : a ≤ Q y b k H A l ∨ d = 0) (hQ' : Q y b k H A h ≤ aa)
    (ha : a < aa) (hd : d ≤ dd)
    (ht : t ∈ Icc l h) (hv : v ≤ P y k H A t)
    (he : 0 < E) (he' : E ≤ exp (b*P y k H A t))
    (htest : 0 ≤ min (twoTest b t v (slope y k A t) E a d ((dd-d)/(aa-a)) l)
      (twoTest b t v (slope y k A t) E a d ((dd-d)/(aa-a)) h)) :
    Safe y b k H A F r := by
  have ht' : t ∈ Icc y 1 := ⟨hl.trans ht.1,ht.2.trans hh⟩
  have hr' : r ∈ Icc y 1 := ⟨hl.trans hr.1,hr.2.trans hh⟩
  let u := (dd-d)/(aa-a)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr ha.le)
  have heq : u*(aa-a) = dd-d := div_mul_cancel₀ _ (sub_pos.mpr ha).ne'
  have hmin : u * Q y b k H A r ≤ P y k H A r + a*u-d := by
    have hc := mul_le_mul_of_nonneg_left (hs.Q_tangent ht' hr'.1 he he') hu
    rw [← mul_div_assoc] at hc
    have htst : 0 ≤ twoTest b t v (slope y k A t) E a d u r := twoTest_nonneg hr htest
    unfold twoTest at htst
    linarith only [hc,htst,hv,hs.tangent ht'.1 hr'.1]
  intro x hx _ hxF
  rcases le_total x u with hxu|hxu
  · rcases le_or_gt a (Q y b k H A r) with hw|hw
    · have hcmp := mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hxu)
      linarith only [hcmp,hmin,hline.2 x hx.le hxF]
    · have hd0 := hQ.resolve_left (fun hl' =>
        hw.not_ge (hl'.trans (hs.Q_mono ⟨hl,hr.1.trans hr'.2⟩ hr' hr.1)))
      linarith only [hd0,hline.2 x hx.le hxF,hs.nonneg r,mul_le_mul_of_nonneg_left hw.le hx.le]
  · have hw := (hs.Q_mono hr' ⟨hr'.1.trans hr.2,hh⟩ hr.2).trans hQ'
    have hcmp := mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hxu)
    linarith only [heq,hmin,hcmp,hline'.2 x hx.le hxF]

end Shape
end Sharp.Windows.Strip.Potential
