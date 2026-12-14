module

public import ProphetSecretary.WindowGrid
public import ProphetSecretary.Proofs.Windows.LogWeight
public import ProphetSecretary.Proofs.Windows.Limits
public import ProphetSecretary.Proofs.Windows.Order
public import ProphetSecretary.Proofs.Windows.Variation
public import ProphetSecretary.Proofs.Windows.Single
public import ProphetSecretary.Proofs.Windows.Grid
import ProphetSecretary.Proofs.Windows.StripAssemble
import ProphetSecretary.Proofs.Windows.FeeChecks.All

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows

variable {n : ℕ}

/-- ps/win.tex:141 · lemma win:exist -/
theorem window_lengths (X : Family n) (hn : 0 < n) (hX : ∀ i, Offer (X i))
    (g : ℝ) (hg : g ∈ Ioo 0 1) :
    ∃ d : Fin n → Fn, (System.mk X g d).solved := by
  exact Length.solve hn hX hg

/-- ps/win.tex:407 · lemma win:order -/
theorem order_masses (A : System n) (ha : A.base) (ht : 1 < A.time 1)
    (hg : 2.4 - 1 < 2*A.g) (U Uc : Fn) (hu : ContinuousOn U unit)
    (hU : AntitoneOn U unit) (hc : AntitoneOn Uc unit)
    (hb : ∀ y ∈ unit, A.F y ≤ U y ∧ Uc y ∈ Icc A.g (min (U y) 2.4))
    (y : ℝ) (hy : y ∈ Ioo 0 1) :
    ∃ σ : Order n, A.Δ y ≤ ∑ i, let z := A.mass y (σ i)
                                let r := 1-∑ j ∈ Finset.univ.filter (· < i), A.mass y (σ j)
                                z * edge A.g y U Uc r z := by
  -- Monotonicity already gives the interval integrability used in the proof.
  clear hu
  exact Profile.order ⟨ha, ht, hg, hU, hc, hb⟩ y hy

/-- ps/win.tex:582 · lemma win:rank -/
theorem winning_key (A : System n) (hn : 0 < n) (hX : ∀ i, Offer (A.X i)) :
    (Measure.pi (fun _ : Fin n => uniform)).map A.winRank = uniform ∧
    ∀ Z : Fn, Measurable Z → (∃ K, ∀ x ∈ unit, |Z x| ≤ K) →
      (∑ i, ∫ t in (0:ℝ)..1, ∫ u in (1-A.ρ i t)..1, Z (t*u)) =
        ∫ r in (0:ℝ)..1, -log r * Z r := by
  exact ⟨Key.law A hn hX, Key.rank_identity A hn hX⟩

/-- ps/win.tex:684 · lemma win:variation -/
theorem variation (A : System n) (ha : A.base) (i : Fin n) (p : Weights)
    (hp : p.valid A.g) (hb : p.between A.g A.F) (θ : ℝ) (hθ : θ ∈ unit) :
    let G := p.interp A.F θ
    let ρ := A.ρ i
    ∃ u : ℝ → Cut,
      (∀ t ∈ unit, (u t).solves ρ G t ∧
        (∀ v : Cut, v.solves ρ G t → EqOn v.Y (u t).Y (Icc 0 t) ∧ EqOn v.w (u t).w (Icc 0 t)) ∧
        ∀ x ∈ Icc 0 t, (u t).w x ∈ Icc (1-A.g) 1 ∧ (u t).Y x ∈ Icc ((1-A.g)*x) x) ∧
      ac (contribution p ρ u) 1 ∧
      ∀ᵐ t ∂uniform, ∃ φ, (u t).variational ρ G t φ ∧
        let Y := (u t).Y
        HasDerivAt (contribution p ρ u) (ρ t * (p.H (Y t) - G (Y t) *
          ∫ x in (0:ℝ)..t, ρ x * p.W (Y x) * φ (Y x))) t := by
  have d := Variation.interp_data ha i hp hb hθ
  have hρ := Variation.is_tail ha i
  obtain ⟨K,hK⟩ := Variation.interp_lipschitz ha hp θ
  obtain ⟨u,s⟩ := d.family
  refine ⟨u,?_,Variation.to_ac (s.cost_AC d hρ hp),s.ae_derivative d hρ hp hK⟩
  intro t ht
  exact ⟨(s.state t ht).solves d,fun _ => s.unique d hρ ht,
    fun _ => Variation.cut_bounds ha i hp hb hθ (s.state t ht) (s.dom t ht)⟩

/-- ps/win.tex:806 · lemma win:single -/
theorem constant_tail (A : System n) (ha : A.base) (i : Fin n) (p : Weights)
    (hp : p.valid A.g) (hb : p.between A.g A.F) (θ : ℝ) (hθ : θ ∈ unit)
    (u : ℝ → Cut) (hu : ∀ t ∈ unit, (u t).solves (A.ρ i) (p.interp A.F θ) t) :
    (∀ t ∈ unit, feasible p A.g t (A.ρ i t) ((u t).Y t)) ∧
    ∀ᵐ t ∂uniform, deriv (contribution p (A.ρ i) u) t ≤
      contributionBound p (A.ρ i) t ((u t).Y t) := by
  exact Single.single A ha i hp hb θ hθ hu

/-- ps/win.tex:1020 · lemma win:grid -/
theorem decreasing_tail (a : Test) (ha : a.valid) (D : Bool) (ρ Y : Fn)
    (q : ℝ) (hq : q ∈ Icc a.q₀ a.q₁) (hr : caps D q a.β ρ)
    (hm : Measurable Y) (hy : ∀ t ∈ unit, feasible a.p a.g t (ρ t) (Y t)) :
    ∃ v, a.allowed D v ∧ residual a.p ρ Y (if D then a.star else 0) ≤ a.total D v := by
  exact Grid.Input.bound (q := q) ⟨⟨ha⟩,hq,hr,hm,hy⟩

/-- ps/win.tex:1115 · lemma win:finite -/
theorem finite_windows :
    ∃ tests : Finset Test, (∀ a ∈ tests, a.certified) ∧
      (∀ g q β, target g q β → ∃ a ∈ tests, a.g = g ∧ a.β = β ∧ q ∈ Icc a.q₀ a.q₁) ∧
      ∀ (k : ℕ) (A : System k) (D : Fin k) (d q β : ℝ),
        A.hypotheses D d q β → 1 < A.time 1 → target A.g q β →
        ∃ a ∈ tests, a.g = A.g ∧ a.β = β ∧ a.covers q A.F := by
  exact Strip.assemble Strip.Saved.selects Strip.FeeChecks.verified

end Sharp.Windows
