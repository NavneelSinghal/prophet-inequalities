module

public import ProphetSecretary.Proofs.Windows.Sum
public import ProphetSecretary.Proofs.Windows.Baseline
public import ProphetSecretary.Proofs.Windows.DeductAssembly

/-! Applying win:sum to a covered profile. The numerical certificate is an
explicit input so the analytic reduction can be checked independently. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal Classical Topology

namespace Sharp.PS.Window
open Windows

def FiniteWindows : Prop :=
  ∃ tests : Finset Test, (∀ a ∈ tests, a.certified) ∧
    (∀ g q β, target g q β → ∃ a ∈ tests, a.g = g ∧ a.β = β ∧ q ∈ Icc a.q₀ a.q₁) ∧
    ∀ (k : ℕ) (A : System k) (D : Fin k) (d q β : ℝ),
      A.hypotheses D d q β → 1 < A.time 1 → target A.g q β →
      ∃ a ∈ tests, a.g = A.g ∧ a.β = β ∧ a.covers q A.F

theorem time_of_test {n : ℕ} {A : System n} {D : Fin n} {d q β : ℝ} {a : Test}
    (ha : A.hypotheses D d q β) (hav : a.certified)
    (hg : a.g = A.g) (hβ : a.β = β) (hc : a.covers q A.F) : A.time 1 ≤ 1 := by
  refine Windows.Sum.certified_time ha hav hg hβ hc
    (baseline ha.1 hav.1 hg hc.2.1) ?_
  intro u v hu hv
  exact Deduct.assembly ha hav.1 hg hc hu hv

theorem time {n : ℕ} (A : System n) {D : Fin n} {d q β : ℝ}
    (ha : A.hypotheses D d q β) (htarget : target A.g q β) (hw : FiniteWindows) :
    A.time 1 ≤ 1 := by
  by_contra! h
  obtain ⟨_,hcert,_,cover⟩ := hw
  obtain ⟨a,hat,hg,hβ,hc⟩ := cover n A D d q β ha h htarget
  have hav := hcert a hat
  exact h.not_ge (time_of_test ha hav hg hβ hc)

end Sharp.PS.Window
