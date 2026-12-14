module

public import ProphetSecretary.Games

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp

def positiveMarks (ν : Law) (B : ℝ) : Prop :=
  ν univ < ⊤ ∧ (∀ᵐ x ∂ν, x ∈ Ioc 0 B)
def firstPositive : Policy := fun _ _ e => 0 < amount e

namespace Game
variable (G : Game)

def change (i : ℕ) (μ : Law) := {G with law := Function.update G.law i μ}
def addStream (ν : Law) := {G with ν := G.ν + ν}
def slots (m N : ℕ) (ν : Law) : Game :=
  {G with active := Iio N ∪ (fun i => N+i) '' G.active
          law := fun i => if i < N then maxLaw ((m : ℝ≥0∞)⁻¹ • ν) else G.law (i-N)}

def clockCount (m : ℕ) (s : ℝ) (t : Fin m → ℝ) :=
  (Finset.univ.filter fun i => 1-s < t i).card
def slotError (ν : Law) (s : ℝ) (m : ℕ) :=
  ∫ t, let N := clockCount m s t
       |(G.slots m N ν).V - (G.addStream (ENNReal.ofReal s • ν)).V| +
       |exp (-(N:ℝ)*ν.real univ/m) - exp (-s*ν.real univ)|
    ∂Measure.pi (fun _ : Fin m => uniform)

def underCount (n : ℕ) := G.active.Finite ∧ G.active.ncard ≤ n ∧ G.ν = 0
def rough := ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
  ∀ x ∈ Ioo (0:ℝ) δ, log (1+G.count x) ≤ K*(1+log (1/x)^2)
def CompactGame := G.Extremal ∧ G.P = 1 ∧ G.V = c ∧ G.J ∈ Icc (1-c) c ∧ G.bounded c ∧ G.rough
def selected (j : ℕ) (A : Set ℝ) := prob G.sample fun ω =>
  G.picked ω ≠ expiry ∧ source (G.picked ω) = j ∧ amount (G.picked ω) ∈ A
def won (j : ℕ) (A : Set ℝ) := prob G.sample fun ω =>
  ∃ e ∈ G.events ω, amount e = G.M ω ∧ source e = j ∧ amount e ∈ A
def minGap (j : ℕ) := ∫ x, G.gap j x ∂G.marks j
def uniqueWinner : Prop := ∀ᵐ ω ∂G.sample, 0 < G.M ω ∧
  ∃! e, e ∈ G.events ω ∧ amount e = G.M ω
def calibrated : Prop :=
  (∀ i ∈ G.active, let j := i+1
                  (∀ x ≥ 0, G.minGap j ≤ G.gap j x) ∧
                  (∀ x, supports (G.law i) x → G.gap j x = G.minGap j) ∧
                  G.minGap j ≤ 0 ∧ (supports (G.law i) 0 → G.minGap j = 0)) ∧
  (∀ x ≥ 0, 0 ≤ G.gap 0 x ∧ (0 < x → supports G.ν x → G.gap 0 x = 0)) ∧
  (∀ j ∈ G.indices, ∀ x > 0, supports (G.marks j) x →
    G.R j x = c * prob G.sample (fun ω => G.rivals j ω < x) ∧
    G.R j x = c * prob G.sample (fun ω => G.rivals j ω ≤ x)) ∧
  G.uniqueWinner ∧
  (∀ j ∈ G.indices, ∀ A, MeasurableSet A → G.selected j A = c * G.won j A) ∧
  G.expiryProb = 1-c ∧ G.duration = c

def strictSupport : Prop := ∀ i ∈ G.active, 0 < G.law i (Ioi 0) →
  ∃ b < G.v (G.active \ {i}) 1, ∀ᵐ x ∂G.law i, x ≤ b

def lowChange (b ε : ℝ) (F : Game) : Prop :=
  F.Enlarged ∧ F.active = G.active ∧ F.J = G.J ∧
  (∀ i ∈ G.active, (F.law i).restrict (Ioi b) = (G.law i).restrict (Ioi b)) ∧
  F.ν ≤ G.ν ∧ F.ν.restrict (Ioi b) = G.ν.restrict (Ioi b) ∧
  (∑' i : G.active, ∫ x in Iic b, x ∂F.law i) ≤ ε ∧
  Summable (fun i : G.active => ∫ x in Iic b, x ∂F.law i)

def K₀ := G.J + ∫ x, x ∂G.ν
end Game

def clipped {n : ℕ} (X : Family n) : Game :=
  let b := fun i => bellman X (Finset.univ.erase i)
  ⟨Iio n, fun j => if h : j < n then (X ⟨j,h⟩).map (fun x => min x (b ⟨j,h⟩))
    else Measure.dirac 0, 0, ∑ i, ∫ x, pos (x-b i) ∂X i, 0⟩

def approaching (n₀ : ℕ) : Prop :=
  ∃ (n : ℕ → ℕ) (X : (k : ℕ) → Family (n k)), (∀ k, n k ≤ n₀ ∧ Valid (X k)) ∧
    Tendsto (fun k => secretary (X k) / prophet (X k)) atTop (𝓝 c)

def mix (μ ν : Law) (ε : ℝ) := ENNReal.ofReal (1-ε) • μ + ENNReal.ofReal ε • ν
def variation (G : Game) (F : Game → ℝ) (A : ℕ → ℝ → ℝ) : Prop :=
  (∀ i ∈ G.active, ∀ μ, Offer μ → (∃ B, ∀ᵐ x ∂μ, x ≤ B) →
    HasDerivWithinAt (fun ε => F (G.change i (mix (G.law i) μ ε)))
      ((∫ x, A (i+1) x ∂μ) - ∫ x, A (i+1) x ∂G.law i) (Ici 0) 0) ∧
  (∀ σ, (∃ B, positiveMarks σ B) →
    HasDerivWithinAt (fun ε => F (G.addStream (ENNReal.ofReal ε • σ)))
      (∫ x, A 0 x ∂σ) (Ici 0) 0 ∧
    (σ ≤ G.ν → HasDerivWithinAt
      (fun ε => F {G with ν := G.ν - ENNReal.ofReal ε • σ}) (-(∫ x, A 0 x ∂σ)) (Ici 0) 0))

/-- The distinguished label has index 0, hence source code 1. -/
structure Normal where
  G : Game
  d : ℝ
  a : ℝ

namespace Normal
variable (E : Normal)
def D := E.G.law 0
def ordinary := E.G.without 1
def O := E.ordinary.M
def q := prob E.ordinary.sample fun ω => E.O ω = 0
def rate := -log E.q
def p := E.D.real {E.d}
def pᵢ (i : ℕ) := (E.G.law i).real (Ioi 0)
def kᵢ (i : ℕ) := -log (1-E.pᵢ i)
def odds (i : ℕ) := E.pᵢ i / (1-E.pᵢ i)
def mean (i : ℕ) := (∫ x, x ∂E.G.law i) / E.pᵢ i
def γ := E.G.ν.real univ
def F (x : ℝ) := prob E.ordinary.sample (fun ω => E.O ω ≤ x)
def Mo := ∫ ω, E.O ω ∂E.ordinary.sample
def KO := ∫ x in (0:ℝ)..E.G.V, -log (E.F x)
def constant := E.D = Measure.dirac E.d
def valid : Prop :=
  E.G.Extremal ∧ E.G.J = 1 ∧ E.G.finiteCount ∧ E.G.bounded E.G.V ∧
  E.G.P = 1 + (∫ ω, E.G.M ω ∂E.G.sample) ∧
  E.G.calibrated ∧ E.G.strictSupport ∧ 0 ∈ E.G.active ∧ (∀ᵐ x ∂E.D, 0 < x) ∧
  (∀ i ∈ E.ordinary.active, E.pᵢ i < 1) ∧ E.q ∈ Ioo 0 1 ∧
  0 < E.d ∧ E.d < E.a ∧ E.p > 0 ∧
  E.a = sInf {x : ℝ | 0 < x ∧ ∃ j ∈ E.ordinary.indices, supports (E.G.marks j) x} ∧
  (∀ᵐ x ∂E.D, x = E.d ∨ x ∈ Ioc E.a E.G.V) ∧
  (∀ j ∈ E.ordinary.indices, E.G.minGap j = 0)

def generating (S : Set ℕ) (s z : ℝ) :=
  exp (s*E.γ*z) * ∏' i : S, (1+E.odds i*z)
def B (S : Set ℕ) (s : ℝ) :=
  (1 + ∫ y, y-E.d ∂E.G.ν)*s*(∫ z in (0:ℝ)..1, E.generating S s z) +
  ∑' i : S, E.odds i*(E.mean i-E.d)*(∫ z in (0:ℝ)..1, E.generating (S \ {i.val}) s z)
def cutoffTime := ∫ ω, ∫ s in (0:ℝ)..1, ind (E.G.W 1 (1-s) ω < E.d) ∂volume ∂E.G.sample
def qExcept (j : ℕ) := prob E.ordinary.sample (fun ω => E.ordinary.rivals j ω = 0)
def contactError (j : ℕ) :=
  |E.G.R j E.a - c*E.p*E.qExcept j| +
  |E.G.A j E.a - (E.a-E.d)*c*E.p*E.qExcept j|
def meanPrice (j : ℕ) (y : ℝ) := y - E.G.A j y / E.G.R j y
end Normal

end Sharp
