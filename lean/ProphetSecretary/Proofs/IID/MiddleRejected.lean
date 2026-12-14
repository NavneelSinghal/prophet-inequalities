module

public import ProphetSecretary.Proofs.IID.MiddlePath
import all ProphetSecretary.Proofs.IID.MiddleResidual

/-! Agreement of the auxiliary rejection probability with the actual one,
iid/lower-bound.tex:217–232. Multiplying their difference by the integrating
factor evaluated at S(v) gives a function with derivative zero. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
namespace Sharp.IID.Middle.Path

theorem P_eq {l c : ℝ} (p : Path l c) {r : Admission.Rule}
    (ha : Continuous r.a) (hb : Continuous r.b) (hh : r.h = p.threshold)
    (hi : ∀ v ∈ Icc c l, r.a (p.S v) = v)
    (hK : ∀ v ∈ Icc c l, p.K v = r.Φ (p.S v))
    (v : ℝ) (hv : v ∈ Icc c l) : p.P v = r.rejected (p.S v) := by
  let F := fun u => exp (area r.a (p.S u)) * (p.P u - r.rejected (p.S u))
  have hs : ContinuousOn p.S (Icc c l) := p.Sc.mono (Icc_subset_Icc_left p.cp.le)
  have hc : ContinuousOn F (Icc c l) :=
    (Real.continuous_exp.comp_continuousOn ((area_cont ha).comp_continuousOn hs)).mul
      (p.Pc.sub ((rejected_cont ha hb).comp_continuousOn hs))
  have h0 := p.S0 c ⟨p.cp.le, le_rfl⟩
  have ht (u : ℝ) (hu : u ∈ Icc c l) : p.S u < r.h := by
    rw [hh]
    exact (p.Smono.monotoneOn hu ⟨p.cl.le,le_rfl⟩ hu.2).trans_lt
      (p.θsep.trans p.threshold_range.1)
  have hh0 : 0 ≤ r.h := h0 ▸ (ht c ⟨le_rfl,p.cl.le⟩).le
  have hz : F c = 0 := by
    simp [F, h0, p.P0, Admission.Rule.rejected, min_eq_left hh0]
  have hd : ∀ u ∈ Ioo c v, HasDerivAt F 0 u := by
    intro u hu
    have hu' : u ∈ Ioo c l := ⟨hu.1,hu.2.trans_le hv.2⟩
    have hm := Ioo_subset_Icc_self hu'
    have ds := (p.ode u ⟨p.cp.trans hu'.1,hu'.2⟩ hu'.1.ne').1
    have dp := (p.early u hu').2.2
    have da := ((darea ha (p.S u)).comp u ds).exp
    have dr := (deriv_rejected ha hb (ht u hm)).comp u ds
    have d := da.mul (dp.sub dr)
    rw [hK u hm, hi u hm] at d
    convert d using 1
    · rfl
    simp only [Function.comp_apply, Pi.sub_apply]
    ring
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun _ => 0) hv.1 (hc.mono (Icc_subset_Icc_right hv.2)) hd
    (intervalIntegrable_const)
  rw [hz, sub_zero, intervalIntegral.integral_zero] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left (exp_pos _).ne')

end Sharp.IID.Middle.Path
