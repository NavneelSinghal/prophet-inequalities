module

public import ProphetSecretary.Prices
public import ProphetSecretary.Proofs.Trials
public import ProphetSecretary.Proofs.Prices.Contact
public import ProphetSecretary.Proofs.Prices.Crossing
public import ProphetSecretary.Proofs.Prices.Moment
public import ProphetSecretary.Proofs.Prices.Move
public import ProphetSecretary.Proofs.Prices.Movement
public import ProphetSecretary.Proofs.Prices.Area
public import ProphetSecretary.Proofs.Prices.Approx
public import ProphetSecretary.Proofs.Prices.Conditional
public import ProphetSecretary.Proofs.Prices.Crossings
public import ProphetSecretary.Proofs.Prices.DensityCombined
public import ProphetSecretary.Proofs.Prices.Early
import ProphetSecretary.Proofs.Prices.Checks.All

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Prices

/-- ps/ran.tex:118 · lemma ran:area -/
theorem area (E : Normal) (h : E.valid) (hb : E.d < top E) :
    let u := data E
    u.r ∈ Ioc 0 u.w ∧ E.G.R 1 u.b - E.G.R 1 u.d = u.m ∧
    u.I = c * (∫ ω, (u.b-E.O ω) * ind (E.O ω ∈ Ioc 0 u.b) ∂E.ordinary.sample) ∧
    u.I ∈ Icc (T₀ E.rate * u.m^2/2) (u.m*(u.b-u.a)) ∧
    (∃ ζ > 0, ∀ x > E.d, supports E.D x → E.a+ζ ≤ x) ∧ c*E.q ≤ E.d ∧
    u.V ≤ c*(1+(1-u.z)*u.b)/(1-c*u.z) ∧
    E.Mo ∈ Icc (u.w*u.a) (u.z*u.V+u.r*u.b-u.I/c) := by
  exact area_verified E h hb (PS.remaining_rates E h).1 (PS.truncated_moment E h).2.2.2.1

/-- ps/ran.tex:350 · lemma ran:slots -/
theorem price_approximation (E : Normal) (h : E.valid) (hb : E.d < top E) :
    (∀ n ≥ 1, (approx E n).sample.map (approx E n).M = E.ordinary.sample.map E.O) ∧
    (∃ μ : ℕ → Measure (Sample × Sample),
      (∀ n ≥ 1, coupling (approx E n) E.ordinary (μ n)) ∧
      ∀ s ∈ Ioc (0:ℝ) 1, Tendsto (fun n => pathError (approx E n) E.ordinary s (μ n)) atTop (𝓝 0)) ∧
    ∀ f : ℝ → ℝ, Continuous f → (∃ K, ∀ x, |f x| ≤ K) →
      Tendsto (fun n => xi (approx E n) E.q f) atTop (𝓝 (xi E.ordinary E.q f)) := by
  exact price_approximation_verified E h hb

/-- ps/ran.tex:427 · lemma ran:density -/
theorem crossings (E : Normal) (h : E.valid) (hb : E.d < top E)
    (n : ℕ) (hn : 0 < n) (hv : top E < (approx E n).V) :
    let G := approx E n
    ∀ᵐ x ∂volume.restrict (Ioo E.d (top E)), ∀ s ∈ Icc 0 ((data E).σ x),
      ∀ δ, displacement G x δ →
        let φ := (data E).φ x s
        E.q*((1+φ/2)*crossing G δ s - φ/2*crossing G δ 0) ≤ deriv (xiCDF G E.q) x := by
  exact crossings_verified E h hb n hn hv

/-- ps/ran.tex:541 · lemma ran:movement -/
theorem movement (G : Game) (h : G.finiteUnit) (hfin : G.active.Finite) (hν : G.ν = 0)
    (a : ℝ) (ha : 0 < a) (hl : ∀ j ∈ G.active, success G j < 1 ∧
      ∀ᵐ y ∂G.law j, y = 0 ∨ a ≤ y)
    (S : Set ℕ) (hS : S ⊆ G.active) (i : ℕ) (hi : i ∈ G.active) (hnS : i ∉ S)
    (x : ℝ) (hx : 0 < x) :
    let l := ∑' j : G.active, -log (1-success G j)
    let p := success G i
    let m := (∫ y, y ∂G.law i)/p
    cut G S x - cut G (insert i S) x ≤ p/(1-p/2) *
      (if x ≤ a then m-x/2 else (m-a/2)/T₀ (l+log (1-p))) := by
  exact movement_verified G h hfin hν a ha hl S hS i hi hnS x hx

/-- ps/ran.tex:642 · lemma ran:combined -/
theorem ordinary_density (E : Normal) (h : E.valid) (hb : E.d < top E)
    (s : ℝ → ℝ) (hs : (data E).lowerTime s) :
    ∀ᵐ x ∂volume.restrict (Ioo E.d (top E)), (data E).density s x ≤ deriv (E.G.R 1) x := by
  exact ordinary_density_verified E h hb s hs

/-- ps/ran.tex:849 · lemma ran:ratio -/
theorem conditional_ratio (E : Normal) (h : E.valid) (hb : E.d < top E)
    (S : Set ℕ) (hS : S ⊆ E.ordinary.active) (ξ : ℝ) (hξ : ξ ∈ Ioc 0 1) :
    (data E).Z * conditional E.ordinary S ξ (fun x => ind (x < E.a)) ≤
      conditional E.ordinary S ξ (fun x => pos (E.a-x)) := by
  exact conditional_ratio_verified E h hb S hS ξ hξ

/-- ps/ran.tex:1025 · lemma ran:compare -/
theorem early_selection (E : Normal) (h : E.valid) (hb : E.d < top E) :
    pre E ≤ (data E).preMax ∧ (data E).comparison := by
  exact early_selection_verified E h hb

/-- ps/ran.tex:1198 · lemma ran:finite -/
theorem incompatible (u : Data) (hr : u.ranges) (hs : u.scalars) (hd : u.densities)
    (ht : u.trials) : False := by
  exact Cert.Node.of_root Cert.Node.initial_excluded u hr hs hd ht

end Sharp.Prices
