module

public import ProphetSecretary.Companion

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.IID

/-- iid/prophet-secretary-with-one-deterministic-offer-and-iid-random-offers.tex:71 · theorem thm:main -/
theorem sharp_ratio :
    lower ≤ C ∧ C < upper ∧ |C - rounded| < 1 / (2 * 10^28) ∧
    Tendsto cn atTop (𝓝 C) ∧ C = CP := by sorry

/-- iid/prophet-secretary-with-one-deterministic-offer-and-iid-random-offers.tex:80 · theorem thm:finite -/
theorem finite_horizons :
    cn 1 = 3/4 ∧ cn 2 = 3/4 ∧ (∀ n ≥ 1, IsAlgebraic ℚ (cn n)) ∧
    (∀ (n : ℕ), 2 ≤ n → cn n - C ∈ Icc 0 (1.41 / ((n:ℝ)+1))) ∧
    ∀ (n : ℕ), 2 ≤ n → rational (RN n) ∧ RN n - C ∈ Icc 0 (1.41 / ((n:ℝ)+1) + 1/(n:ℝ)) := by sorry

/-- iid/preliminaries.tex:14 · proposition prop:one -/
theorem one : cn 1 = 3/4 := by sorry

/-- iid/preliminaries.tex:53 · lemma lem:reduce -/
theorem reduction :
    (∀ (n : ℕ), 1 ≤ n → ∀ d ≥ 0, ∀ μ, Offer μ →
      let X := anchored n d μ
      let Y := anchored n d (reduce d μ)
      prophet Y = prophet X ∧ secretary Y ≤ secretary X) ∧
    (∀ d ν, poissonInput d ν →
      let G := restricted d ν
      let F := restricted d (ν.restrict (Ioi d))
      F.P = G.P ∧ F.V ≤ G.V) ∧
    (∀ n ≥ 1, cn n = reducedFinite n) ∧ CP = infRates univ := by sorry

/-- iid/preliminaries.tex:106 · lemma lem:insert -/
theorem insertion (I : Ranked) (r : Policy) (hr : I.legal r)
    (td : Option ℝ) (ht : ∀ t, td = some t → t ∈ Icc (0:ℝ) 1)
    (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) (ha : A ⊆ Icc 0 1 ×ˢ Icc 0 I.rate) :
    prob (I.draws td) (fun z => Ranked.inside A (I.chosen r z)) =
      (∫ p in A, I.acceptProb r td p) ∧
    (∫ z, if Ranked.inside A (I.chosen r z) then I.x (amount (I.chosen r z)) else 0 ∂I.draws td) =
      ∫ p in A, I.x p.2 * I.acceptProb r td p := by sorry

/-- iid/preliminaries.tex:148 · lemma lem:poissonbellman -/
theorem poisson_bellman (I : Ranked) :
    I.equations I.V I.W ∧
    (∀ v w, I.equations v w → EqOn v I.V (Icc 0 1) ∧ EqOn w I.W (Icc 0 1)) ∧
    (∀ s ∈ Ioc (0:ℝ) 1, HasDerivWithinAt I.W
      (s * (∫ z, pos (I.x z-I.U s) ∂I.ranks) + max I.d (I.V s)) (Icc 0 1) s) ∧
    Tendsto I.U (𝓝[>] 0) (𝓝 I.d) ∧ I.game.V = I.U 1 ∧
    I.game.Legal I.threshold ∧ I.game.value I.threshold = I.game.V ∧
    (∀ v w, v ∈ Ioo 0 I.rate → w ∈ Ioo 0 I.rate → v ≤ w →
      ∀ z, z ≤ I.x w → z ≤ I.x v) := by sorry

/-- iid/finite-poisson-comparison.tex:7 · proposition prop:finite -/
theorem finite_to_poisson (n : ℕ) (hn : 2 ≤ n) : CP ≤ cn n := by sorry

/-- iid/finite-poisson-comparison.tex:95 · proposition prop:reverse -/
theorem poisson_to_finite (I : Ranked) (n : ℕ) (hn : 1 ≤ n) :
    (n:ℝ)/(n+1) * f (I.rate/(n+1))^2 * cn n ≤ I.ratio := by sorry

/-- iid/finite-poisson-comparison.tex:132 · corollary cor:equal -/
theorem equivalent : Tendsto cn atTop (𝓝 CP) ∧ C = CP := by sorry

/-- iid/upper-bound.tex:2 · proposition prop:upper -/
theorem upper_bound : CP < upper ∧ C < upper := by sorry

/-- iid/lower-bound.tex:8 · lemma lem:rank -/
theorem rank_criterion (I : Ranked) (r : Policy) (hr : I.legal r) (g : ℝ) (hg : g ∈ Icc 0 1)
    (h : (g ≤ 1 - I.miss r ∧ ∀ v ∈ Icc 0 I.rate, g*(1-exp (-v)) ≤ I.L r v) ∨
      (g*exp (-I.rate) ≤ I.β r ∧ ∀ᵐ v ∂I.ranks, g*exp (-v) ≤ I.ℓ r v)) :
    g*I.game.P ≤ I.earn r := by sorry

/-- iid/lower-bound.tex:29 · lemma lem:mass -/
theorem mass (I : Ranked) (r : Policy) (hr : I.legal r) (g : ℝ) (hg : g ∈ Ioo 0 1)
    (l : ℝ → ℝ) (hl : ContinuousOn l (Icc 0 I.rate)) (he : l =ᵐ[I.ranks] I.ℓ r)
    (hb : I.β r = g*exp (-I.rate))
    (hm : ∀ v ∈ Icc 0 I.rate, l 0-l v = g*(1-exp (-v))) :
    I.earn r = g*I.game.P + (1-g-I.miss r)/I.rate * (∫ v, I.x v ∂I.ranks) ∧
    (I.miss r ≤ 1-g → g*I.game.P ≤ I.earn r) := by sorry

/-- iid/lower-bound.tex:75 · proposition prop:all-rates -/
theorem all_rates (I : Ranked) : lower ≤ I.ratio ∧
    (I.rate ≤ 0.30 ∨ 0.55 ≤ I.rate → 0.722635390 ≤ I.ratio) := by sorry

/-- iid/lower-bound.tex:343 · proposition prop:localize -/
theorem localize : infRates univ = infRates {l | |l-anchorRate| < 1/10^13} ∧
    infRates univ = infRates (Iic 0.410) := by sorry

/-- iid/finite-horizons.tex:7 · corollary cor:horizon -/
theorem horizon (n : ℕ) (hn : 2 ≤ n) :
    cn n - C ∈ Icc 0 (1.41 / ((n:ℝ)+1)) := by sorry

/-- iid/finite-horizons.tex:53 · proposition prop:lp -/
theorem finite_dimensional (n K : ℕ) (hn : 1 ≤ n) (hK : 1 ≤ K) :
    Ω n K ≤ (cn n)⁻¹ ∧ (cn n)⁻¹ ≤ Ω n K + (n:ℝ)/K ∧ IsAlgebraic ℚ (cn n) := by sorry

/-- iid/finite-horizons.tex:103 · proposition prop:two -/
theorem two : cn 2 = 3/4 := by sorry

/-- iid/finite-horizons.tex:149 · proposition prop:three -/
theorem three : cn 3 ≤ 1714857508/2289148885 ∧ (1714857508:ℝ)/2289148885 < 3/4 := by sorry

end Sharp.IID
