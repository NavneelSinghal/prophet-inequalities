module

public import ProphetSecretary.Proofs.Fixed.RaisedCheckData
import all ProphetSecretary.Proofs.Fixed.CentralODE
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Fixed.RaisedCheck
open Loss
variable {l a z G d B x k s : ℝ} {ν : Law} {p : Schedule} {φ : Fn}


/-! Equality up to the reference mark and the unit slope extension
of fix-num.tex 72–89. For the pending price we compare s U(s),
so the derivative is regular at the initial endpoint. -/

private theorem decrease {f : Fn} {r : ℝ} (hc : ContinuousOn f unit)
    (hr : 0 ≤ r) (hs : s ∈ Icc r 1)
    (hd : ∀ t ∈ Ioo r s, ∃ d, HasDerivAt f d t ∧ d ≤ 0) : f s ≤ f r := by
  have hh (t) (ht : t ∈ interior (Icc r s)) := hd t (by rwa [interior_Icc] at ht)
  have he := antitoneOn_of_deriv_nonpos (convex_Icc r s)
    (hc.mono (Icc_subset_Icc hr hs.2))
    (fun t ht => (hh t ht).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun t ht => (hh t ht).choose_spec.1.deriv.trans_le (hh t ht).choose_spec.2)
  exact he (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1) hs.1

namespace Data
variable (h : Data l a z p φ)
include h

theorem affine_bellman : Bellman (affine l a) l (fun x => 1-l*x) :=
  Linear.bellman h.rate h.small h.alpha

theorem affine_v (hs : s ∈ unit) : (affine l a).v s ≤ p.v s := by
  refine Central.compare (l := l) (fun u _ =>
    (Linear.v_deriv h.rate a u).continuousAt.continuousWithinAt)
    h.spent_cont h.start.symm ?_ s hs
  intro t ht
  refine ⟨_,_,h.affine_bellman.used t ht,h.used t ht,?_⟩
  linarith only [h.lower (p.v t)]

private theorem affine_deriv (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => t * (affine l a).U t)
      (s * (1-l*(affine l a).U s) + pos ((affine l a).v s)) s := by
  apply ((hasDerivAt_id' s).fun_mul (h.affine_bellman.pending s hs)).congr_deriv
  unfold gap
  have := hs.1
  field_simp
  ring

theorem affine_U (hs : s ∈ unit) : (affine l a).U s ≤ p.U s := by
  rcases hs.1.eq_or_lt with rfl|hs'
  · rw [h.zero,h.affine_bellman.zero]
  apply le_of_mul_le_mul_left _ hs'
  refine Central.compare (l := l) (f := fun t => t * (affine l a).U t)
    (g := fun t => t * p.U t) (continuousOn_id.mul h.affine_bellman.cont)
    (continuousOn_id.mul h.cont) (by simp) ?_ s hs
  intro t ht
  refine ⟨_,_,h.affine_deriv ht,h.pending t ht,?_⟩
  have he : pos ((affine l a).v t) ≤ pos (p.v t) :=
    max_le_max (h.affine_v (Ioo_subset_Icc_self ht)) le_rfl
  linarith only [he, mul_le_mul_of_nonneg_left (h.lower (p.U t)) ht.1.le]

theorem eq_v (hs : s ∈ unit) (hz : (affine l a).v s ≤ z) :
    p.v s = (affine l a).v s := by
  have hc : ContinuousOn (affine l a).v unit := fun u _ =>
    (Linear.v_deriv h.rate a u).continuousAt.continuousWithinAt
  have hd := decrease (h.spent_cont.sub hc) le_rfl hs (by
    intro t ht
    have hu : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1,ht.2.trans_le hs.2⟩
    have hv := Ioo_subset_Icc_self hu
    refine ⟨_,(h.used t hu).sub (h.affine_bellman.used t hu),sub_nonpos.mpr ?_⟩
    exact (h.anti (h.affine_v hv)).trans_eq (h.exact_drift _
      ((h.affine_bellman.spent hv hs ht.2.le).trans hz)))
  simp only [Pi.sub_apply,h.start,sub_self] at hd
  exact le_antisymm (sub_nonpos.mp hd) (h.affine_v hs)

theorem eq_U (hs : s ∈ unit) (hz : (affine l a).U s ≤ z) :
    p.U s = (affine l a).U s := by
  rcases hs.1.eq_or_lt with rfl|hs'
  · rw [h.zero,h.affine_bellman.zero]
  have hc : ContinuousOn (fun t => t*p.U t-t*(affine l a).U t) unit :=
    (continuousOn_id.mul h.cont).sub (continuousOn_id.mul h.affine_bellman.cont)
  have hd := decrease hc le_rfl hs (by
    intro t ht
    have hu : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1,ht.2.trans_le hs.2⟩
    have hv := Ioo_subset_Icc_self hu
    have he := (h.affine_bellman.mono hv hs ht.2.le).trans hz
    refine ⟨_,(h.pending t hu).fun_sub (h.affine_deriv hu),sub_nonpos.mpr ?_⟩
    rw [h.eq_v hv ((h.affine_bellman.order _ hv).trans he)]
    exact add_le_add (mul_le_mul_of_nonneg_left
      ((h.anti (h.affine_U hv)).trans_eq (h.exact_drift _ he)) ht.1.le) le_rfl)
  simp only [zero_mul,sub_self] at hd
  exact le_antisymm (le_of_mul_le_mul_left (sub_nonpos.mp hd) hs') (h.affine_U hs)

theorem slope_U {r : ℝ} (hz : 0 ≤ z) (hr : 0 ≤ r) (hs : s ∈ Icc r 1) :
    p.U s - s ≤ p.U r - r := by
  apply decrease (h.cont.sub continuousOn_id) hr hs
  intro t ht
  have hu : t ∈ Ioo (0:ℝ) 1 := ⟨hr.trans_lt ht.1,ht.2.trans_le hs.2⟩
  have hv := Ioo_subset_Icc_self hu
  have hd : HasDerivAt p.U (φ (p.U t) - gap p t) t := by
    have he : p.U =ᶠ[nhds t] (fun u => u * p.U u / u) :=
      (eventually_gt_nhds hu.1).mono fun u h => (mul_div_cancel_left₀ _ h.ne').symm
    apply HasDerivAt.congr_of_eventuallyEq _ he
    convert (h.pending t hu).fun_div (hasDerivAt_id' t) hu.1.ne' using 1
    unfold gap
    have := hu.1
    field_simp
    ring
  refine ⟨_,hd.sub (hasDerivAt_id' t),sub_nonpos.mpr ?_⟩
  have he := h.zero.ge.trans (h.mono ⟨le_rfl,zero_le_one⟩ hv hv.1)
  have hg : 0 ≤ gap p t := div_nonneg
    (sub_nonneg.mpr (max_le (h.order _ hv) he)) hv.1
  linarith only [hg,h.anti he,h.exact_drift 0 hz]

theorem slope_v {r : ℝ} (hz : 0 ≤ z) (hr : a ≤ r) (hs : s ∈ Icc r 1) :
    p.v s - s ≤ p.v r - r := by
  have hr' := h.alpha.1.le.trans hr
  apply decrease (h.spent_cont.sub continuousOn_id) hr' hs
  intro t ht
  have hu : t ∈ Ioo (0:ℝ) 1 := ⟨hr'.trans_lt ht.1,ht.2.trans_le hs.2⟩
  refine ⟨_,(h.used t hu).sub (hasDerivAt_id' t),sub_nonpos.mpr ?_⟩
  have he := (not_le.mp (mt (Linear.v_sign (s:=t) (a:=a) h.rate).mp
    (hr.trans_lt ht.1).not_ge)).le.trans (h.affine_v (Ioo_subset_Icc_self hu))
  linarith only [h.anti he,h.exact_drift 0 hz]

end Data
end Sharp.Fixed.RaisedCheck
