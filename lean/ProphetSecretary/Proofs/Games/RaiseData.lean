module

public import ProphetSecretary.Proofs.Games.NormalFinal
public import ProphetSecretary.Proofs.Games.TrialSurvival

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Raise
open Game
variable {G : Game} {B x b u : ℝ} {F : Game} {i j : ℕ} {y : ℝ} {μ : Law}

def Z (G : Game) (i : ℕ) (y : ℝ) :=
  normalize ((G.sample.map (G.rivals (i+1))).restrict (Iio y))

def erase (μ : Law) (y : ℝ) : Law :=
  μ.restrict (Ici y) + μ (Iio y) • Measure.dirac 0

def old (G : Game) (i : ℕ) (y : ℝ) : Game :=
  {G with law := fun k => if k = i then (G.raised i y).law k else erase (G.law k) y,
          ν := G.ν.restrict (Ici y)}

structure Setup (G : Game) (i : ℕ) (y : ℝ) : Prop where
  unit : G.finiteUnit
  bound : G.bounded G.V
  active : i ∈ G.active
  level : y ∈ Ioc 0 G.V
  beat : 0 < G.beat i y
  eq : G.beat i y = prob G.sample (fun w => G.rivals (i+1) w ≤ y)

end Sharp.PS.Raise
