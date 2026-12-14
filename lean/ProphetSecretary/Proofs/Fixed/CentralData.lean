module

public import ProphetSecretary.Proofs.Fixed.RankCap

/-! The terms in the adjustment for the raised stream in fix.tex:1124–1169. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.Central
open Loss
variable {F : Reduction} {ν : Law} {z : ℝ} {i : ℕ}

def liftLaw (F : Reduction) (z : ℝ) :=
  F.logTotal.map (fun y => max y (F.d + F.G*z))

def δ (F : Reduction) (x : ℝ) := F.l - F.logTotal.real (Ioi (F.d + F.G*x))

def change (F : Reduction) (x : ℝ) :=
  C * exp (-F.l) * (exp (δ F x)-1) - δ F x * F.R (F.d + F.G*x)

def meanLength (l a x : ℝ) := ∫ u in (0:ℝ)..1, (affine l a).totalLength x u

def second (l a x : ℝ) := (∫ u in (0:ℝ)..1, ((affine l a).totalLength x u)^2)/2

def credit (l a z y : ℝ) := ∫ x in min y z..z, C₁ l a x

def line (F : Reduction) (z : ℝ) (t : ℕ → Tangent) (i : ℕ) :=
  (t i).line F.l F.a (cap F.l F.a z) F.G (F.E.kᵢ i) true

def Comparison := ∀ (l a z G : ℝ), centralRange l a → reference l a z → scale l a z G →
    ∀ k ∈ Ioc 0 l,
    ∃ t : Tangent, t.valid l a k ∧ Monotone (t.line l a (cap l a z) G k true) ∧
      ∀ ν p, raised l a z G ν p → ∀ x ∈ Icc (0:ℝ) 1,
        0.000001 ≤ t.line l a (cap l a z) G k true x +
          (∫ y in min x z..z, C₁ l a y)/success k - p.L l k x - p.pair l 1 x

end Sharp.Fixed.Central
