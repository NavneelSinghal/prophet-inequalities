module

public import ProphetSecretary.Proofs.IID.MiddlePath
public import ProphetSecretary.Proofs.IID.MiddleSchedule
import Mathlib.Tactic.Ring

/-! Recover the integral for the terminal Z from the two arcs of the rank ODE. -/

@[expose] public section
noncomputable section
open Real Set
namespace Sharp.IID.Middle.Path

theorem accumulates {l c : ℝ} (p : Path l c) {r : Admission.Rule}
    (hi : ∀ v ∈ Icc c l, r.a (p.S v) = v)
    (hp : ∀ v ∈ Icc c l, p.P v = r.rejected (p.S v)) :
    Equations.Accumulates r l c p.θ p.S p.Z := by
  refine ⟨p.S0 0 ⟨le_rfl,p.cp.le⟩,p.Z0,p.Zc,?_⟩
  intro v hv hne w hw
  obtain ⟨hs,_,_,hz⟩ := p.ode v hv hne
  rw [hw.unique hs]
  rcases hne.lt_or_gt with h|h
  · have ho := p.off v ⟨hv.1,h⟩
    exact ⟨Or.inl ho,hz.congr_deriv (by rw [ho]; ring)⟩
  · have ht : v ∈ Icc c l := ⟨h.le,hv.2.le⟩
    exact ⟨Or.inr (hi v ht),hz.congr_deriv (by rw [hp v ht]; ring)⟩

theorem Z_eq {l c : ℝ} (p : Path l c) {r : Admission.Rule}
    (he : Equations r l c p.θ p.S p.k) (ha : Continuous r.a)
    (hi : ∀ v ∈ Icc c l, r.a (p.S v) = v)
    (hp : ∀ v ∈ Icc c l, p.P v = r.rejected (p.S v)) :
    p.Z l = Zf r l (p.θ l) (p.S l) :=
  he.accumulated ha (p.accumulates hi hp) (right_mem_Icc.mpr p.lp.le)

theorem implements_of_P {l c : ℝ} (p : Path l c) {r : Admission.Rule}
    (hr : r.Valid l) (ht : r.Times l p.θ p.S) (hb : Continuous r.b) (ha : Continuous r.a)
    (hh : r.h = p.threshold) (inv : ∀ v ∈ Icc 0 l, r.b (p.θ v) = v)
    (hi : ∀ v ∈ Icc c l, r.a (p.S v) = v)
    (tail : ∀ t ∈ Icc (p.θ l) 1, r.b t = l) (hA : ∀ t ∈ Icc (p.S l) 1, r.a t = l)
    (hp : ∀ v ∈ Icc c l, p.P v = r.rejected (p.S v)) : Implements l p.H := by
  have he : Equations r l c p.θ p.S p.k := by
    refine ⟨hb,p.θc,p.Sc,p.kc,p.θ0,p.k0,p.kp,p.θu,
      fun v hv => inv v (Ioo_subset_Icc_self hv),tail,?_⟩
    intro v hv hne
    obtain ⟨hs,hθ,hk,_⟩ := p.ode v hv hne
    refine ⟨p.slope v,hs,?_⟩
    have hP : p.P v * p.slope v = r.rejected (p.S v) * p.slope v := by
      rcases hne.lt_or_gt with h|h
      · simp [p.off v ⟨hv.1,h⟩]
      · rw [hp v ⟨h.le,hv.2.le⟩]
    rw [← hP]
    exact ⟨hθ,hk⟩
  exact he.implements_terminal p.lp hr ht ha p.χu hh p.θsep.le hA (p.accumulates hi hp)

end Sharp.IID.Middle.Path
