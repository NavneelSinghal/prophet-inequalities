module

public import ProphetSecretary.Thresholds

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Fixed

/-- A finite reduction. The game has one sure amount d on label 0.
Zero-only labels have been discarded. The family of log measures is
specified by its tails, including jumps, in original amount units. -/
structure Reduction where
  E : Normal
  logLaw : ℕ → Law
  G : ℝ
  plan : Schedule

namespace Reduction
variable (F : Reduction)
def labels := F.E.ordinary.active
def l := F.E.rate
def a := F.plan.α
def d := F.E.d
def logTotal := Measure.sum fun i : F.labels => F.logLaw i.val
def tail (i : ℕ) (x : ℝ) := (F.E.G.law i).real (Ioi x)
def logTail (i : ℕ) (x : ℝ) := -log (1-F.tail i x)
def base : Prop :=
  F.E.G.finiteUnit ∧ F.E.G.ν = 0 ∧ F.E.G.active.Finite ∧
  0 ∈ F.E.G.active ∧ F.E.constant ∧ 0 < F.d ∧
  F.l ∈ Icc 0.04 0.65 ∧ F.a ∈ Ioo 0 1 ∧ 1 ≤ F.G ∧ F.d = F.G*u F.l F.a ∧
  (∀ i ∈ F.labels, F.E.pᵢ i ∈ Ioo 0 1 ∧
    (∀ᵐ y ∂F.E.G.law i, y = 0 ∨ F.d < y) ∧
    F.logLaw i univ < ⊤ ∧ (∀ᵐ y ∂F.logLaw i, F.d < y) ∧
    ∀ x ≥ (0:ℝ), (F.logLaw i).real (Ioi x) = F.logTail i x)
def linearPlan := F.plan = affine F.l F.a ∧ F.G = 1 + (∫ y, y-F.d ∂F.logTotal)
def referenceLaw (ν : Law) : Prop :=
  ν univ < ⊤ ∧ ν.real univ = F.l ∧ (∃ B, ∀ᵐ y ∂ν, y ∈ Icc F.d B) ∧
  F.G = 1 + (∫ y, y-F.d ∂ν) ∧ F.plan.streamPrices F.d F.G ν
def standard := F.linearPlan ∨ ∃ ν, F.referenceLaw ν

def test : Policy := fun _ E e =>
  let s := remaining e
  if source e = 1 then s ≤ F.a else
    amount e > F.d + F.G * (if ∃ b ∈ E, source b = 1 then F.plan.v s else F.plan.U s)
def copy := F.E.G.value F.test
def improvement (ω : Sample) :=
  let e := first (eligible F.test 0 (F.E.G.events ω))
  let t := (ω.1 0).1
  if e.1 < t then F.E.G.score e else
    t + max F.d (F.E.ordinary.v (F.E.ordinary.pending ω t) (1-t))
def gain := (∫ ω, F.improvement ω ∂F.E.G.sample) - F.copy

def threshold (z t : ℝ) := F.d + F.G*F.plan.W z t
def qualifies (i : ℕ) (z t : ℝ) := ∫ ξ in (0:ℝ)..t, F.tail i (F.threshold z ξ)
def survive (S : Set ℕ) (z t : ℝ) := ∏' i : S, (1-F.qualifies i z t)
def loss (i : ℕ) := F.plan.average fun z t =>
  F.survive (F.labels \ {i}) z t * ∫ y in Ioi (F.threshold z t),
    ((1-F.qualifies i z t)*F.logTail i y - F.tail i y)
def R (y : ℝ) := F.plan.average fun z t => F.survive F.labels z t * ind (F.threshold z t < y)
def lossSum := ∑' i : F.labels, F.loss i
def adjustment (ν : Law) :=
  let Λ := fun μ : Law => fun x => μ.real (Ioi x)
  (∫ y in Ioi (0:ℝ), F.R y * (Λ F.logTotal y - Λ ν y)) +
  C * (∫ y in Ioi F.d, exp (-Λ F.logTotal y) - exp (-Λ ν y))
def refund := F.plan.average fun z t =>
  F.survive F.labels z t * (∫ y, pos (F.threshold z t-y) ∂F.logTotal)

def z (i : ℕ) :=
  let p := F.E.pᵢ i
  let pre := 1-(∫ s in F.a..1, F.tail i (F.d+F.G*F.plan.U s))
  F.a*(1-p)/(pre-F.a*p)
def e (i : ℕ) := F.E.mean i-F.d
def Lavg (H : ℝ) := Lstar F.l F.a H -
  ∑' i : F.labels, σ F.a (F.E.kᵢ i)*(H-F.e i)
def Δ (i : ℕ) :=
  let S := F.labels \ {i}
  ∑' A : Finset ℕ, if (A : Set ℕ) ⊆ S then
    (∏ j ∈ A, F.z j) * (∏' j : ↥(S \ (A : Set ℕ)), (1-F.z j)) *
      (F.E.B (insert i (A : Set ℕ)) F.a - F.E.B (A : Set ℕ) F.a)
    else 0

def normalizeMark (y : ℝ) := (y-F.d)/F.G
def draw (i : ℕ) := (normalize ((F.E.G.law i).restrict (Ioi 0))).map F.normalizeMark
def logDraw (i : ℕ) := (normalize (F.logLaw i)).map F.normalizeMark
def pairBound (i : ℕ) :=
  let θ := 1/2+F.E.kᵢ i/12
  ∫ xy, F.plan.average (fun z t =>
    F.survive (F.labels \ {i}) z t *
      (θ*pos (min xy.1 xy.2-F.plan.W z t)-F.plan.b z t xy.1 * pos (xy.2-F.plan.W z t)))
    ∂(F.draw i).prod (F.logDraw i)
def bounded (H : ℝ) := ∀ i ∈ F.labels, ∀ᵐ y ∂F.E.G.law i, y-F.d ≤ H
end Reduction

end Sharp.Fixed
