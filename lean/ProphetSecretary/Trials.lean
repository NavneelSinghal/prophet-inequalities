module

public import ProphetSecretary.Extremal

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp

namespace Game
variable (G : Game)

def finiteUnit := G.Enlarged ∧ G.J = 1 ∧ G.finiteCount
def restores (F : Game) (σ : ℕ → Law) :=
  G.finiteUnit ∧ F.finiteUnit ∧ F.active = G.active ∧ F.ν = G.ν + σ 0 ∧
  (∀ j ∈ G.indices, σ j univ < ⊤ ∧ ∀ᵐ x ∂σ j, 0 < x) ∧
  ∀ i ∈ G.active, G.law i + σ (i+1) = F.law i + (σ (i+1) univ) • Measure.dirac 0

def trialSum (σ : ℕ → Law) (f : ℕ → ℝ → ℝ) :=
  ∑' j : G.indices, ∫ x, f j x ∂σ j
def Tadd (σ : ℕ → Law) := G.trialSum σ fun j x =>
  ∫ t in (0:ℝ)..1, ∫ ω, pos (x-G.W j t ω) ∂G.sample
def beat (i : ℕ) (y : ℝ) := prob G.sample fun ω => G.rivals (i+1) ω < y
def raised (i : ℕ) (y : ℝ) :=
  let Z := normalize ((G.sample.map (G.rivals (i+1))).restrict (Iio y))
  G.change i (((G.law i).prod Z).map (fun p => max p.1 p.2))
def erased (i : ℕ) (y : ℝ) (j : ℕ) :=
  if j = i+1 then (0 : Law) else (G.marks j).restrict (Ioo 0 y)
def jointGain (i j : ℕ) (x s : ℝ) :=
  ∫ ω, pos (x-G.v (((G.without (i+1)).without j).pending ω (1-s)) s) ∂G.sample
def integratedGain (i j : ℕ) (x : ℝ) := ∫ s in (0:ℝ)..1, G.jointGain i j x s
def meanTime (i j : ℕ) (x : ℝ) :=
  (∫ s in (0:ℝ)..1, s * G.jointGain i j x s)/G.integratedGain i j x
def observedPending (j : ℕ) (t : ℝ) (ω : Sample) (i : ℕ) : Bool :=
  decide (i ∈ (G.without j).pending ω t)
end Game

def limiting (d : ℝ) (ν : Law) := 0 < d ∧ (∃ B, positiveMarks ν B) ∧
  ν.real univ ∈ Ioo 0.04 0.65 ∧ (restricted d ν 1).V = c * (restricted d ν 1).P
def approximant (d : ℝ) (ν : Law) (m : ℕ) :=
  let H := (m:ℝ) ^ (1/4:ℝ)
  anchored m d (maxLaw ((m : ℝ≥0∞)⁻¹ • (ν + ENNReal.ofReal (1/H) • Measure.dirac H)))

end Sharp
