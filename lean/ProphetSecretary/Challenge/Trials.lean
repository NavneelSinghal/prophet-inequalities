module

public import ProphetSecretary.Trials

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.PS

/-- ps/lift.tex:16 · lemma lem:rank -/
theorem percentile (E : Normal) (h : E.valid) (i : ℕ) (hi : i ∈ E.G.active)
    (y : ℝ) (hy : 0 < y) (hs : supports (E.G.law i) y) (hne : i ≠ 0 ∨ y ≠ E.d) :
    let f := E.G.beat i y
    f * max 0.150 (0.277/(1+1.085*f)) ≤ (E.G.law i).real (Iio y) := by sorry

/-- ps/lift.tex:51 · lemma lem:survival -/
theorem conditional_survival (G : Game) (hb : ∃ B, G.bounded B) (hJ : G.J = 1)
    (hν : G.finiteCount) (he : 0 ≤ G.bonus) (j : ℕ) (hj : j ∈ G.indices)
    (t : ℝ) (ht : t ∈ Icc 0 1) :
    G.expiryProb ≤ G.α j ∧ (G.Extremal → G.expiryProb = 1-c) ∧
    ∀ A : Set (ℕ → Bool), MeasurableSet A →
      G.α j * prob G.sample (fun ω => G.observedPending j t ω ∈ A) ≤
        prob G.sample (fun ω => G.observedPending j t ω ∈ A ∧ G.H j t ω) := by sorry

/-- ps/lift.tex:134 · lemma lift:restore -/
theorem restore (G F : Game) (σ : ℕ → Law) (h : G.restores F σ) :
    c * (1 + ∫ ω, G.M ω ∂G.sample) + (1-c)*F.Tadd σ ≤ F.V := by sorry

/-- ps/lift.tex:291 · lemma lift:two -/
theorem raise_bounds (E : Normal) (h : E.valid) (i : ℕ) (hi : i ∈ E.G.active)
    (y : ℝ) (hy : 0 < y) (hs : supports (E.G.law i) y) (hne : i = 0 → E.a < y) :
    let G := E.G
    let Δ := (G.raised i y).V - G.V
    let σ := G.erased i y
    (1-c) * G.trialSum σ (fun j x => (1-G.meanTime i j x)*G.integratedGain i j x) ≤ Δ ∧
    Δ ≤ (G.law i).real (Iio y) / G.beat i y * G.trialSum σ (G.integratedGain i) := by sorry

/-- ps/contact.tex:9 · lemma lem:contact -/
theorem contact (E : Normal) (h : E.valid) :
    (∀ j ∈ E.ordinary.indices, 0 < E.G.marks j {E.a} →
      E.contactError j = 0 ∧ E.meanPrice j E.a = E.d) ∧
    ((∀ j ∈ E.ordinary.indices, E.G.marks j {E.a} = 0) →
      ∀ (j : ℕ → ℕ) (y : ℕ → ℝ), (∀ n, j n ∈ E.ordinary.indices ∧
        0 < y n ∧ supports (E.G.marks (j n)) (y n)) →
      Antitone y → Tendsto y atTop (𝓝 E.a) →
      Tendsto (fun n => E.contactError (j n)) atTop (𝓝 0) ∧
      Tendsto (fun n => E.meanPrice (j n) (y n)) atTop (𝓝 E.d)) := by sorry

/-- ps/cap.tex:59 · lemma lem:first -/
theorem first_offer (E : Normal) (h : E.G.finiteUnit) (S : Set ℕ) (hS : S ⊆ E.G.active)
    (s : ℝ) (hs : s ∈ Ioc 0 1) (hd : 0 ≤ E.d) (hν : ∀ᵐ y ∂E.G.ν, E.d ≤ y)
    (hl : ∀ i ∈ S, E.pᵢ i < 1 ∧ ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d ≤ y) :
    let F := E.G.subset S s
    let w := F.value firstPositive
    w-E.d = (E.generating S s 1)⁻¹ * (E.B S s-E.d) ∧
    pos (E.d-F.V) = pos (E.d-w) := by sorry

/-- ps/cap.tex:163 · lemma lem:cutoff -/
theorem cutoff (E : Normal) (h : E.valid) (hd : E.d ≤ 1) (δ : ℝ)
    (hδ : δ ∈ Icc 0 (min E.d (1/2))) (hK : δ + E.rate*(E.d+δ)/2 ≤ E.KO) :
    c*E.q ≤ E.cutoffTime ∧ E.cutoffTime ≤ E.d*(1-δ)+max E.d (1/2)*δ^2 := by sorry

/-- ps/cap.tex:270 · lemma lem:mass -/
theorem minimum_mass (E : Normal) (h : E.valid) (hq : E.q ∈ Icc 0.25 0.52205) :
    0.45*E.q ≤ E.p := by sorry

/-- ps/cap.tex:412 · corollary cap:remaining -/
theorem remaining_rates (E : Normal) (h : E.valid) :
    0.52205 < E.q ∧ E.rate ∈ Ioo 0 0.65 := by sorry

/-- ps/cap.tex:436 · lemma lem:moment -/
theorem truncated_moment (E : Normal) (h : E.valid) :
    (∀ A : Set Sample, MeasurableSet A → 0 < E.G.sample.real A →
      let β := E.G.sample.real A
      sqrt (1+c*β^2/(1-c))-1 ≤ ∫ ω in A, E.G.M ω ∂E.G.sample) ∧
    c/sqrt (1-c) ≤ E.G.V ∧ 1.3606 < c/sqrt (1-c) ∧ E.G.V < 1.93 ∧
    E.rate ∈ Ioo 0.04 0.65 := by sorry

/-- ps/win.tex:16 · theorem thm:windows -/
theorem window_guarantees : 0.72 ≤ c ∧
    ∀ E : Normal, E.valid → E.q ∈ Ioc 0 0.52205 → (0.25 ≤ E.q → 0.45*E.q ≤ E.p) →
      0.72263539 * E.G.P ≤ E.G.V := by sorry

/-- ps/ran.tex:8 · lemma lem:ranbase -/
theorem constant_distinguished (E : Normal) (h : E.valid) : E.constant := by sorry

/-- ps/fix.tex:8 · theorem thm:fixed -/
theorem ordinary_excess (E : Normal) (h : E.valid) (hd : E.constant)
    (hl : E.rate ∈ Icc 0.04 0.65) :
    C * E.G.P + 0.000001 * (∑' i : E.ordinary.active, E.pᵢ i * E.kᵢ i) ≤ E.G.V ∧
    c = C ∧ ∀ i ∈ E.ordinary.active, E.pᵢ i = 0 := by sorry

/-- ps/conclusion.tex:10 · corollary cor:finiteapprox -/
theorem finite_approximations : (∃ d ν, limiting d ν) ∧
    ∀ d ν, limiting d ν →
      Tendsto (fun m => secretary (approximant d ν m) / prophet (approximant d ν m)) atTop (𝓝 c) := by sorry

end Sharp.PS
