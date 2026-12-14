module

public import ProphetSecretary.Extremal

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.PS

/-- ps/intro.tex:23 · theorem thm:main -/
theorem sharp_secretary : c = C ∧ ∀ (n : ℕ), 1 ≤ n → c < psAt n := by sorry

/-- Supporting target · finiteBellman -/
theorem bellman_value (n : ℕ) (X : Family n) (h : ∀ i, Offer (X i)) :
    secretary X = bellman X Finset.univ := by sorry

/-- ps/intro.tex:123 · proposition thm:restricted -/
theorem restricted_stream : C < 0.72263539 ∧
    ∀ d ≥ 0, ∀ (ν : Law) (J : ℝ), 0 ≤ J → ν univ < ⊤ →
      (∃ B, ∀ᵐ x ∂ν, x ∈ Icc 0 B) → C * (restricted d ν J).P ≤ (restricted d ν J).V := by sorry

/-- ps/intro.tex:161 · lemma lem:half -/
theorem first_bound : 1/2 ≤ c ∧ c ≤ C ∧ C < 0.723 := by sorry

/-- ps/at.tex:47 · lemma lem:slots -/
theorem slots (G : Game) (ν : Law) (B : ℝ) (hν : positiveMarks ν B)
    (hG : G.bounded B) (h0 : G.bonus = 0) (s : ℝ) (hs : s ∈ Ioc 0 1) :
    let F := G.subset G.active s
    (∀ (m N : ℕ), 1 ≤ m → N ≤ m →
      let S := F.addStream (ENNReal.ofReal ((N:ℝ)/m) • ν)
      let L := F.slots m N ν
      let γ := ν.real univ
      maxLaw (ENNReal.ofReal ((N:ℝ)/m) • ν) =
        (Measure.pi (fun _ : Fin N => maxLaw ((m : ℝ≥0∞)⁻¹ • ν))).map
          (fun x => sSup (insert 0 (range x))) ∧
      S.sample.map S.M = L.sample.map L.M ∧
      |S.V-L.V| ≤ (B+G.J)*(Real.pi*γ/(2*sqrt m)+γ^2/(2*m))) ∧
    Tendsto (F.slotError ν s) atTop (𝓝 0) := by sorry

/-- ps/at.tex:201 · proposition at:universal -/
theorem universal (G : Game) (hG : G.Enlarged) : c * G.P ≤ G.V := by sorry

/-- ps/at.tex:262 · lemma at:clip -/
theorem clip (n : ℕ) (X : Family n) (hX : ∀ i, Offer (X i)) :
    let G := clipped X
    c*G.P ≤ G.V ∧ G.V ≤ secretary X ∧ prophet X ≤ G.P ∧ G.J ≤ G.V := by sorry

/-- ps/at.tex:329 · lemma at:counts -/
theorem counts (n : ℕ → ℕ) (X : (k : ℕ) → Family (n k))
    (hX : ∀ k, Valid (X k) ∧ prophet (X k) = 1)
    (hc : Tendsto (fun k => secretary (X k)) atTop (𝓝 c)) :
    let f := fun x k => (clipped (X k)).count x
    (∀ x > 0, BddAbove (range (f x))) ∧
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ ∀ x ∈ Ioo (0:ℝ) δ,
      log (1+limsup (f x) atTop) ≤ K*(1+log (1/x)^2) := by sorry

/-- ps/at.tex:397 · proposition at:compactprop -/
theorem compactness : (∃ G : Game, G.CompactGame) ∧
    ∀ n, approaching n → ∃ G : Game, G.CompactGame ∧ G.underCount n := by sorry

/-- ps/at.tex:568 · lemma lem:slope -/
theorem time_and_stopping (G : Game) (hG : G.Enlarged) (hJ : 0 < G.J) :
    let slope := fun s₀ : ℝ => ∃ κ > (0:ℝ), ∀ S ⊆ G.active, ∀ s ∈ Ioc (0:ℝ) 1,
      s₀ ≤ s → ∀ t ∈ Ioc s 1, κ*(t-s) ≤ G.v S t-G.v S s
    (∀ s₀ ∈ Ioo (0:ℝ) 1, slope s₀) ∧ (G.finiteCount → slope 0) ∧
    (∀ S ⊆ G.active, ContinuousOn (G.v S) (Ioc 0 1)) ∧ G.Legal G.optimal ∧
    G.value G.optimal = G.V ∧ ∀ᵐ ω ∂G.sample, ∀ e ∈ G.events ω,
      amount e ≠ G.price {b ∈ G.events ω | b.1 < e.1} e := by sorry

/-- ps/at.tex:744 · lemma at:variation -/
theorem first_variations (G : Game) (hG : G.Enlarged) (hJ : 0 < G.J) :
    variation G Game.V G.A ∧ variation G Game.P G.excess := by sorry

/-- ps/at.tex:838 · lemma lem:cal -/
theorem calibration (G : Game) (hG : G.Extremal) : G.calibrated := by sorry

/-- ps/at.tex:932 · lemma at:delete -/
theorem selection (G : Game) (hG : G.Extremal) :
    (∀ j ∈ G.indices, ∀ x > 0, 0 < G.R 0 x ∧ G.R 0 x ≤ G.R j x) ∧ G.strictSupport ∧
    (G.CompactGame → Summable (fun i : G.active => ∫ x, x ∂G.law i) ∧
      Integrable id G.ν ∧ IntegrableOn G.count (Ioc 0 c) ∧
      (∑' i : G.active, ∫ x, x ∂G.law i) + (∫ x, x ∂G.ν) = ∫ x in (0:ℝ)..c, G.count x) := by sorry

/-- ps/at.tex:1042 · lemma at:small -/
theorem small_amounts (G : Game) (hG : G.CompactGame) (ω : ℝ → ℝ)
    (hω : Tendsto ω (𝓝[>] 0) (𝓝 0)) :
    ∀ ε > (0:ℝ), ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ F, G.lowChange b (ω b) F →
      ∀ j ∈ G.indices, ∀ y ∈ Ioc 0 b,
        |F.R j y / y - G.α j/G.K₀| < ε ∧ |F.A j y / y^2 - G.α j/(2*G.K₀)| < ε := by sorry

/-- ps/at.tex:1152 · proposition at:floor -/
theorem positive_floor (G : Game) (hG : G.CompactGame) :
    ∃ b > (0:ℝ), ∀ᵐ ω ∂G.sample, b ≤ G.M ω := by sorry

/-- ps/at.tex:1321 · theorem thm:attain -/
theorem normalized : (∃ E : Normal, E.valid) ∧
    ∀ n, approaching n → ∃ E : Normal, E.valid ∧ E.G.underCount n := by sorry

end Sharp.PS
