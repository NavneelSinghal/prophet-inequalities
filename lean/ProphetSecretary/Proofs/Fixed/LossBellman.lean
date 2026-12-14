module

public import ProphetSecretary.Proofs.Fixed.LossEstimate
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical
namespace Sharp.Fixed.Loss


/-! Derivation of the bending inequality fix:bend from the first-order
Bellman equations. The drift need only be Lipschitz, even at atoms.
We prove that (U-v₊)/s decreases on each side of the cutoff. -/

variable {F : Reduction}

def gap (p : Schedule) (s : ℝ) := (p.U s - pos (p.v s))/s

structure Bellman (p : Schedule) (l : ℝ) (φ : Fn) : Prop where
  cont : ContinuousOn p.U unit
  zero : p.U 0 = 0
  mono : MonotoneOn p.U unit
  spent : MonotoneOn p.v unit
  order : ∀ s ∈ unit, p.v s ≤ p.U s
  cutoff : ∀ s ∈ Ioo (0:ℝ) 1, p.v s ≤ 0 ↔ s ≤ p.α
  anti : Antitone φ
  one : φ 0 = 1
  lip : Monotone (fun u => φ u + l*u)
  pending : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt p.U (φ (p.U s) - gap p s) s
  used : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt p.v (φ (p.v s)) s

namespace Bellman
variable {p : Schedule} {φ : Fn} {l s : ℝ} (b : Bellman p l φ)
include b

theorem upper_slope (hs : s ∈ Ioo (0:ℝ) 1) : φ (p.U s) - gap p s ≤ 1 := by
  have hu : 0 ≤ p.U s := b.zero.ge.trans (b.mono ⟨le_rfl,zero_le_one⟩
    (Ioo_subset_Icc_self hs) hs.1.le)
  exact (sub_le_self _ (div_nonneg (sub_nonneg.mpr (max_le
    (b.order s (Ioo_subset_Icc_self hs)) hu)) hs.1.le)).trans ((b.anti hu).trans_eq b.one)

/-- sU(s) is at least s² times the current drift divided by two. -/
theorem half_drift (hs : s ∈ Ioo (0:ℝ) 1) : s * φ (p.U s) ≤ 2*p.U s := by
  let f := fun t => t * p.U t - (t:ℝ)^2*φ (p.U s)/2
  have hc : ContinuousOn f (Icc 0 s) := (continuousOn_id.mul
    (b.cont.mono (Icc_subset_Icc le_rfl hs.2.le))).sub
      (((continuousOn_id.pow 2).mul continuousOn_const).div_const 2)
  have hd (t : ℝ) (ht : t ∈ interior (Icc 0 s)) :
      HasDerivAt f (t*(φ (p.U t) - φ (p.U s)) + pos (p.v t)) t := by
    rw [interior_Icc] at ht
    have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1,ht.2.trans hs.2⟩
    convert ((hasDerivAt_id' t).fun_mul (b.pending t ht')).sub
      (((hasDerivAt_pow 2 t).mul_const (φ (p.U s))).div_const 2) using 1
    unfold gap
    have ht0 := ht.1
    norm_num
    field_simp
    ring
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 s) hc
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) (fun t ht => by
      rw [(hd t ht).deriv]
      rw [interior_Icc] at ht
      exact add_nonneg (mul_nonneg ht.1.le (sub_nonneg.mpr (b.anti
        (b.mono ⟨ht.1.le,ht.2.le.trans hs.2.le⟩ (Ioo_subset_Icc_self hs) ht.2.le))))
          (le_max_right _ _))
  have hh := hm (left_mem_Icc.mpr hs.1.le) (right_mem_Icc.mpr hs.1.le) hs.1.le
  unfold f at hh
  apply le_of_mul_le_mul_left _ hs.1
  linarith only [hh]

theorem gap_anti (ha : p.α ∈ Ioo (0:ℝ) 1) : AntitoneOn (gap p) (Ioo (0:ℝ) 1) := by
  have hc : ContinuousOn (gap p) (Ioo (0:ℝ) 1) :=
    ((b.cont.mono Ioo_subset_Icc_self).sub
      ((show ContinuousOn p.v (Ioo 0 1) from fun t ht =>
        (b.used t ht).continuousAt.continuousWithinAt).sup continuousOn_const)).div
          continuousOn_id (fun t ht => ht.1.ne')
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (hne : t ≠ p.α) :
      ∃ d ≤ (0:ℝ), HasDerivAt (gap p) d t := by
    have ht0 := ht.1
    have hu := b.pending t ht
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have he : gap p =ᶠ[nhds t] (fun u => p.U u / u) := by
        filter_upwards [Ioo_mem_nhds ht.1 hlt] with u hu'
        simp only [gap,pos,max_eq_right ((b.cutoff u ⟨hu'.1,hu'.2.trans ha.2⟩).mpr hu'.2.le),
          sub_zero]
      refine ⟨_, ?_, (hu.fun_div (hasDerivAt_id' t) ht0.ne').congr_of_eventuallyEq he⟩
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      rw [he.eq_of_nhds, sub_mul,div_mul_cancel₀ _ ht0.ne']
      linarith [b.half_drift ht]
    · have he : gap p =ᶠ[nhds t] (fun u => (p.U u - p.v u) / u) := by
        filter_upwards [Ioo_mem_nhds hgt ht.2] with u hu'
        have hv : 0 ≤ p.v u := (lt_of_not_ge fun hn =>
          hu'.1.not_ge ((b.cutoff u ⟨ha.1.trans hu'.1,hu'.2⟩).mp hn)).le
        simp only [gap,pos,max_eq_left hv]
      refine ⟨_, ?_, ((hu.sub (b.used t ht)).fun_div (hasDerivAt_id' t) ht0.ne').congr_of_eventuallyEq he⟩
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      rw [he.eq_of_nhds, sub_mul, sub_mul,div_mul_cancel₀ _ ht0.ne']
      simp only [Pi.sub_apply]
      have hv := b.order t (Ioo_subset_Icc_self ht)
      linarith only [hv,mul_le_mul_of_nonneg_right (b.anti hv) ht0.le]
  have hm (a d : ℝ) (ha' : 0 < a) (hd' : d < 1) (hh : d ≤ p.α ∨ p.α ≤ a) :
      AntitoneOn (gap p) (Icc a d) := by
    have hg (t : ℝ) (ht : t ∈ interior (Icc a d)) :
        ∃ e ≤ (0:ℝ), HasDerivAt (gap p) e t := by
      rw [interior_Icc] at ht
      exact hd t ⟨ha'.trans ht.1,ht.2.trans hd'⟩ (by rcases hh with hh|hh <;> linarith [ht.1,ht.2])
    apply antitoneOn_of_deriv_nonpos (convex_Icc a d) (hc.mono (Icc_subset_Ioo ha' hd'))
    · exact fun t ht => (hg t ht).choose_spec.2.differentiableAt.differentiableWithinAt
    · intro t ht; obtain ⟨_,he,he'⟩ := hg t ht; exact he'.deriv.trans_le he
  intro u hu v hv huv
  by_cases hv' : v ≤ p.α
  · exact hm u v hu.1 hv.2 (Or.inl hv') ⟨le_rfl,huv⟩ ⟨huv,le_rfl⟩ huv
  by_cases hu' : p.α ≤ u
  · exact hm u v hu.1 hv.2 (Or.inr hu') ⟨le_rfl,huv⟩ ⟨huv,le_rfl⟩ huv
  have hu'' := le_of_not_ge hu'
  have hv'' := le_of_not_ge hv'
  exact (hm p.α v ha.1 hv.2 (Or.inr le_rfl) ⟨le_rfl,hv''⟩ ⟨hv'',le_rfl⟩ hv'').trans
    (hm u p.α hu.1 ha.2 (Or.inl le_rfl) ⟨le_rfl,hu''⟩ ⟨hu'',le_rfl⟩ hu'')

end Bellman

theorem shape_of_bellman (h : F.base) {φ : Fn} (b : Bellman F.plan F.l φ) : Shape F := by
  refine ⟨b.cont,b.mono,b.spent,b.order,?_⟩
  have hh : MonotoneOn (fun s => s-F.plan.U s) unit := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (continuousOn_id.sub b.cont)
      (fun s hs => ?_) (fun s hs => ?_)
    · rw [interior_Icc] at hs
      exact ((hasDerivAt_id' s).sub (b.pending s hs)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      exact ((hasDerivAt_id' s).sub (b.pending s hs)).deriv.ge.trans'
        (sub_nonneg.mpr (b.upper_slope hs))
  let f := fun s => F.plan.U s + F.l*s^2/2
  have hd (s : ℝ) (hs : s ∈ interior unit) :
      HasDerivAt f (φ (F.plan.U s) - gap F.plan s + F.l*s) s := by
    rw [unit,interior_Icc] at hs
    convert (b.pending s hs).add (((hasDerivAt_pow 2 s).const_mul F.l).div_const 2) using 1
    norm_num
    ring
  apply MonotoneOn.convexOn_of_deriv (convex_Icc 0 1)
    (b.cont.add ((continuousOn_const.mul (continuousOn_id.pow 2)).div_const 2))
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
  intro x hx y hy hxy
  change deriv f x ≤ deriv f y
  rw [(hd x hx).deriv,(hd y hy).deriv]
  have hl : 0 ≤ F.l := le_trans (by norm_num) h.2.2.2.2.2.2.1.1
  have h1 := mul_le_mul_of_nonneg_left (hh (interior_subset hx) (interior_subset hy) hxy) hl
  have h2 := b.lip (b.mono (interior_subset hx) (interior_subset hy) hxy)
  rw [interior_Icc] at hx hy
  have h3 := b.gap_anti h.2.2.2.2.2.2.2.1 hx hy hxy
  dsimp only at h1 h2
  linarith only [h1,h2,h3]

end Sharp.Fixed.Loss
