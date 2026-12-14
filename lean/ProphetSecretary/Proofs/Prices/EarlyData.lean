module

public import ProphetSecretary.Proofs.Prices.AreaData
public import ProphetSecretary.Proofs.Games.TrialFinite

/-! The two costs in ran.tex, lines 1051–1124. The coefficients p and q
allow the same comparison to count selections (1,0) or losses (0,1).
A smooth upper bound f is used first, before taking its limit. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Early
open Game PS PS.Flow

structure Smooth (f : ℝ → ℝ → ℝ) : Prop where
  cont : Continuous (Function.uncurry f)
  nn : ∀ s ∈ Icc (0:ℝ) 1, ∀ y ≥ 0, 0 ≤ f s y
  bdd : ∃ K : ℝ, ∀ s ∈ Icc (0:ℝ) 1, ∀ y ≥ 0, f s y ≤ K
  zero : ∀ s ∈ Icc (0:ℝ) 1, f s 0 = 0

def count (G : Game) (f : ℝ → ℝ → ℝ) (S : State) (s : ℝ) : ℝ :=
  (∫ u in (0:ℝ)..s, u * ∫ y, f u y ∂G.ν) +
    ∑ i ∈ S, (∫ u in (0:ℝ)..s, u * ∫ y, f u y ∂G.law i) / s

def cost (G : Game) (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ y, (∫ s in (0:ℝ)..1, s * f s y) ∂(G.without 1).intensity

def weight (u : Data) (p q s y : ℝ) :=
  if u.db+s/2 < y then p + q*pos (u.b+s/2-y) else 0

def reject (E : Normal) : ℝ := Trial.pay E.G E.G E.G 1 (fun v => pos (v-top E))

end Sharp.Prices.Early
