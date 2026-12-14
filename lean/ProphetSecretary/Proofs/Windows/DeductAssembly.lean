module

public import ProphetSecretary.Proofs.Windows.DeductDeriv
public import ProphetSecretary.Proofs.Windows.DeductKernel

/-! The correction to the distinguished tail in win.tex:872–923.
Choose a cut at each interpolation parameter, with the specified cuts
at both endpoints. The derivative estimate is then integrated by the
mean value theorem. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal Classical Topology

namespace Sharp.Windows.Deduct
variable {n : ℕ} {A : System n} {D : Fin n} {d q β : ℝ} {a : Test}

private theorem choose_cuts (ha : A.hypotheses D d q β) (hav : a.valid)
    (hg : a.g = A.g) (hc : a.covers q A.F) {u v : Cut}
    (hu : u.solves (fun _ => 1) A.F a.star)
    (hv : v.solves (fun _ => 1) a.p.L a.star) :
    ∃ U : ℝ → Cut, U 1 = u ∧ U 0 = v ∧
      ∀ t ∈ unit, (U t).solves (fun _ => 1) (a.p.interp A.F t) a.star := by
  have hh (t : ℝ) : ∃ U : Cut,
      (t = 1 → U = u) ∧ (t = 0 → U = v) ∧
      (t ∈ unit → U.solves (fun _ => 1) (a.p.interp A.F t) a.star) := by
    by_cases h₁ : t = 1
    · subst t
      have he : a.p.interp A.F 1 = A.F := by ext x; simp [Weights.interp]
      rw [he]
      exact ⟨u,fun _ => rfl,fun x => (one_ne_zero x).elim,fun _ => hu⟩
    by_cases h₀ : t = 0
    · subst t
      have he : a.p.interp A.F 0 = a.p.L := by ext x; simp [Weights.interp]
      rw [he]
      exact ⟨v,fun x => (h₁ x).elim,fun _ => rfl,fun _ => hv⟩
    by_cases ht : t ∈ unit
    · obtain ⟨w,hw⟩ := interp_cut ha hav hg hc ht
      exact ⟨w,fun x => (h₁ x).elim,fun x => (h₀ x).elim,fun _ => hw⟩
    · exact ⟨u,fun _ => rfl,fun x => (h₀ x).elim,fun x => (ht x).elim⟩
  choose U hU using hh
  exact ⟨U,(hU 1).1 rfl,(hU 0).2.1 rfl,fun t => (hU t).2.2⟩

theorem assembly (ha : A.hypotheses D d q β) (hav : a.valid)
    (hg : a.g = A.g) (hc : a.covers q A.F) {u v : Cut}
    (hu : u.solves (fun _ => 1) A.F a.star)
    (hv : v.solves (fun _ => 1) a.p.L a.star) :
    (∫ x in (0:ℝ)..a.star, a.p.H (u.Y x)) ≤ (∫ x in (0:ℝ)..a.star, a.p.H (v.Y x)) -
      ∫ y in (0:ℝ)..1, a.p.χ y * (A.F y - a.p.L y) := by
  obtain ⟨U,hu₁,hu₀,hU⟩ := choose_cuts ha hav hg hc hu hv
  have hp := hav.2.2.2.1
  let L := a.p.L
  let dY (y : ℝ) := A.F y - L y
  let Y (t : ℝ) := (U t).Y a.star
  let C := cost L dY Y a.p.H
  have hs (t) (ht : t ∈ unit) := interp_subst ha hav hg hc ht (hU t ht)
  have he (t) (ht : t ∈ unit) : (∫ x in (0:ℝ)..a.star, a.p.H ((U t).Y x)) = C t :=
    (hs t ht).2.2 a.p.H
  have ht : Track L dY Y a.star (exp (-A.F 0)) := by
    refine ⟨hp.1.1,(Profile.F_cont ha.1).sub hp.1.1,fun t h => (hs t h).1,
      exp_pos _,fun t h => (hs t h).2.1,?_⟩
    intro t h
    have hh := (hs t h).2.2 (fun _ => 1)
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at hh
    exact hh.symm
  let I (t : ℝ) := ∫ x in (0:ℝ)..Y t,
    ((K a.p (G L dY t) 1 (Y t) - a.p.H x)/(ζ (G L dY t) 1 (Y t) x)^2) *
      (∫ w in x..Y t, dY w)
  have hd (t) (h : t ∈ unit) : HasDerivWithinAt C (-I t) unit t := ht.deriv hp h
  obtain ⟨t,h,hc'⟩ := exists_hasDerivAt_eq_slope C (fun t => -I t) zero_lt_one
    (fun t h => (hd t h).continuousWithinAt)
    (fun t h => (hd t (Ioo_subset_Icc_self h)).hasDerivAt (Icc_mem_nhds h.1 h.2))
  have h' := Ioo_subset_Icc_self h
  have hk : (∫ y in (0:ℝ)..1, a.p.χ y * (A.F y - a.p.L y)) ≤ I t :=
    kernel_bound hp (Profile.F_cont ha.1) hc.2.1 (ht.pos t h') (hc.2.2 t h' _ (hU t h'))
  rw [sub_zero,div_one] at hc'
  rw [← hu₁,← hu₀,he 1 one,he 0 zero]
  linarith only [hk,hc']

end Sharp.Windows.Deduct
