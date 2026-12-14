module

public import ProphetSecretary.Proofs.Games.SmallFinal
public import ProphetSecretary.Proofs.Games.CalUnique
public import ProphetSecretary.Proofs.Games.FloorAlpha
public import ProphetSecretary.Proofs.Games.FloorCDF

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Floor
open Game
variable {G : Game} {B x b u : ℝ} {F : Game} {j : ℕ} {μ : Law}

/-- For each inactive low outcome of a label, pay the fixed amount z.
The original clock and the probability of each high outcome are retained. -/
def reset (μ : Law) (b z : ℝ) : Law :=
  μ.restrict (Ioi b) + μ (Iic b) • Measure.dirac z

/-- Labels in S have been restored, all remaining low label values are zero.
The stream is specified separately to allow restoration by finite bands. -/
def stage (G : Game) (b : ℝ) (S : Set ℕ) (ν : Law) : Game :=
  {G with law := fun i => if i ∈ S then G.law i else reset (G.law i) b 0, ν := ν}

def blank (G : Game) (b : ℝ) := stage G b ∅ (G.ν.restrict (Ioi b))

def single (G : Game) (b : ℝ) (i : ℕ) :=
  (blank G b).change i (reset (G.law i) b b)

def allowance (G : Game) (b : ℝ) :=
  b + ∑' i : G.active, ∫ x in Iic b, x ∂G.law i

def p (G : Game) (b : ℝ) := prob G.sample (fun w => G.M w ≤ b)
def H (G : Game) (j : ℕ) (b : ℝ) := prob G.sample (fun w => G.rivals j w ≤ b)
def m (G : Game) (b : ℝ) := ∫ w in {w | G.M w ≤ b}, G.M w ∂G.sample
def fraction (G : Game) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | i+1, b => (G.law i).real (Iic b)

def NoFloor (G : Game) := ∀ b > (0:ℝ), 0 < p G b

def Accurate (G : Game) (b : ℝ) : Prop :=
  ∀ F, G.lowChange b (allowance G b) F → ∀ j ∈ G.indices, ∀ x ∈ Ioc 0 b,
    G.α j * x * 0.99999 ≤ G.K₀ * F.R j x ∧ G.K₀ * F.R j x ≤ G.α j * x * 1.00001 ∧
    G.α j * x^2 * 0.99999 ≤ 2*G.K₀ * F.A j x ∧ 2*G.K₀ * F.A j x ≤ G.α j * x^2 * 1.00001

end Sharp.PS.Floor
