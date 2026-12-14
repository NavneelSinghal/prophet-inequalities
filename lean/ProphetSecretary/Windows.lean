module

public import ProphetSecretary.Model
public import Mathlib.Analysis.Convex.Function

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows

abbrev Fn := ℝ → ℝ
def unit : Set ℝ := Icc 0 1
def h (t : ℝ) := max (0.150*t) (0.277*t/(1+1.085*t))
def caps (dist : Bool) (q β : ℝ) (ρ : Fn) :=
  AntitoneOn ρ unit ∧ MapsTo ρ unit unit ∧ ∀ᵐ t ∂uniform,
    if dist then (t < q → ρ t = 1) ∧ (q < t → ρ t ≤ 1-max (β*q) (h t))
    else ρ t ≤ 1-max q (h t)

structure System (n : ℕ) where
  X : Family n
  g : ℝ
  length : Fin n → Fn

namespace System
variable {n : ℕ} (A : System n)

/-- Smaller indices take priority in a tie. -/
def Q (i : Fin n) (u : ℝ) :=
  let x := quantile (A.X i) u
  ∏ j ∈ Finset.univ.erase i, (A.X j).real (if j < i then Iio x else Iic x)
def ρ (i : Fin n) (t : ℝ) := prob uniform fun u => t < A.Q i u
def wins (u : Fin n → ℝ) (i : Fin n) :=
  ∀ j, if j < i then quantile (A.X j) (u j) < quantile (A.X i) (u i)
       else quantile (A.X j) (u j) ≤ quantile (A.X i) (u i)
def winRank (u : Fin n → ℝ) := ∑ i, ind (A.wins u i)*u i*A.Q i (u i)
def B (i : Fin n) (s : ℝ) := 1 - ∫ u, pos (A.length i (A.Q i u)-s) ∂uniform
def S (s : ℝ) := ∏ i, A.B i s
def others (i : Fin n) (s : ℝ) := ∏ j ∈ Finset.univ.erase i, A.B j s
def solved : Prop :=
  (∀ i, ContinuousOn (A.length i) unit ∧ StrictMonoOn (A.length i) unit ∧
    A.length i 0 = 0 ∧ 0 < A.B i 0 ∧
    ∀ x ∈ unit, (∫ s in (0:ℝ)..A.length i x, A.others i s) = A.g*x) ∧ A.S 0 = 1-A.g
def base : Prop := 0 < n ∧ (∀ i, Offer (A.X i)) ∧ A.g ∈ Ioo 0 1 ∧ A.solved
def time (y : ℝ) := sInf {s : ℝ | 0 ≤ s ∧ A.g*y ≤ ∫ v in (0:ℝ)..s, A.S v}
def x (i : Fin n) (y : ℝ) := (∫ v in (0:ℝ)..A.time y, A.others i v)/A.g
def F (y : ℝ) := A.g / A.S (A.time y)
def Δ (y : ℝ) := ∑ i, ∫ u, pos (A.Q i u - A.x i y) ∂uniform
def mass (y : ℝ) (i : Fin n) :=
  ∫ u, A.Q i u * ind (A.x i y < A.Q i u) ∂uniform

def hypotheses (D : Fin n) (d q β : ℝ) : Prop :=
  A.base ∧ 0 < d ∧ q ∈ Ioo 0 1 ∧
  (∀ i, ∃ b, ∀ᵐ x ∂A.X i, x ≤ b) ∧ (∀ᵐ x ∂A.X D, d ≤ x) ∧
  (∀ i, i ≠ D → ∀ᵐ x ∂A.X i, x = 0 ∨ d < x) ∧
  q = ∏ i ∈ Finset.univ.erase D, (A.X i).real {0} ∧ β*q ≤ (A.X D).real {d} ∧
  ∀ i, caps (decide (i = D)) q β (A.ρ i)
end System

def edge (g y : ℝ) (U Uc : Fn) (r z : ℝ) :=
  let b := max g ((1 - ∫ v in (0:ℝ)..y, U v)/(1-y))
  let ε := (∫ v in (0:ℝ)..1, U v)-1
  let E := fun t => max (g*(y-t)) ((∫ v in t..y, Uc v)-ε)
  let den := fun δ t => r*exp (-b*z*δ)-z*E t
  sSup (insert 0 {δ : ℝ | 0 < δ ∧ (∀ t ∈ Icc 0 y, 0 < den δ t) ∧
    (∫ t in (0:ℝ)..y, 1/den δ t) ≤ 1-δ})

def ac (f : Fn) (t : ℝ) := ∃ v : Fn, IntegrableOn v (Icc 0 t) ∧
  ∀ x ∈ Icc 0 t, f x = f 0 + ∫ u in (0:ℝ)..x, v u

def piecewise (f : Fn) (step : Bool) : Prop :=
  ∃ D : Finset ℝ, ∀ x ∈ unit, ∀ y ∈ unit, x < y → (∀ d ∈ D, d ∉ Icc x y) →
    ∀ u ∈ unit, f ((1-u)*x+u*y) = if step then f x else (1-u)*f x+u*f y
def linear (f : Fn) := ContinuousOn f unit ∧ piecewise f false
def steps (f : Fn) := piecewise f true ∧ Measurable f

structure Weights where
  L : Fn
  U : Fn
  W : Fn
  χ : Fn
  ℓ : Fn
  ω : Fn

namespace Weights
variable (p : Weights)
def H (y : ℝ) := ∫ v in (0:ℝ)..y, p.W v
def Z (y : ℝ) := p.H y + p.ℓ y
def between (g : ℝ) (F : Fn) := ∀ y ∈ unit, g ≤ p.L y ∧ p.L y ≤ F y ∧ F y ≤ p.U y
def valid (g : ℝ) : Prop :=
  linear p.L ∧ linear p.U ∧ AntitoneOn p.L unit ∧ AntitoneOn p.U unit ∧
  steps p.W ∧ steps p.χ ∧ linear p.ℓ ∧ MonotoneOn p.Z unit ∧ Measurable p.ω ∧
  (∀ y ∈ unit, p.χ y ∈ unit ∧ p.W y ∈ Icc 0 ((1-p.χ y)*p.L y*p.U y) ∧ 0 ≤ p.ω y) ∧
  ∀ x ∈ unit, ∀ᵐ y ∂volume.restrict (Icc ((1-g)*x) x), p.ω x ≤ y*p.W y
def interp (F : Fn) (θ y : ℝ) := p.L y + θ*(F y-p.L y)
end Weights

/-- Integral form of the two absolutely continuous boundary equations. -/
structure Cut where
  Y : Fn
  w : Fn
namespace Cut
variable (u : Cut)
def solves (ρ G : Fn) (t : ℝ) : Prop :=
  MapsTo u.Y (Icc 0 t) unit ∧ ContinuousOn u.w (Icc 0 t) ∧ (∀ x ∈ Icc 0 t, 0 < u.w x) ∧
  (∀ x ∈ Icc 0 t, u.Y x = ∫ s in (0:ℝ)..x, u.w s) ∧
  IntegrableOn (fun x => ρ x * G (u.Y x)) (Icc 0 t) ∧
  ∀ x ∈ Icc 0 t, u.w x = exp (-(∫ s in x..t, ρ s * G (u.Y s)))
def inverse (t y : ℝ) := sInf {x ∈ Icc (0:ℝ) t | y ≤ u.Y x}
def variational (ρ G : Fn) (t : ℝ) (φ : Fn) :=
  let Y := u.Y t
  let I := Icc 0 Y
  φ 0 = 0 ∧ HasDerivWithinAt φ 1 I Y ∧ ConcaveOn ℝ I φ ∧ (∀ y ∈ I, y ≤ φ y) ∧
  ∀ᵐ y ∂volume.restrict I, let x := u.inverse t y
                          HasDerivAt (deriv φ) (ρ x * deriv G y * φ y / u.w x) y
end Cut

def contribution (p : Weights) (ρ : Fn) (u : ℝ → Cut) (t : ℝ) :=
  ∫ x in (0:ℝ)..t, ρ x * p.H ((u t).Y x)
def ζ (G : Fn) (b Y y : ℝ) := 1-b*(∫ u in y..Y, G u)
def K (p : Weights) (G : Fn) (b Y : ℝ) :=
  let A := ∫ y in (0:ℝ)..Y, 1/(ζ G b Y y)^2
  let AH := ∫ y in (0:ℝ)..Y, p.H y/(ζ G b Y y)^2
  (p.H Y + b*G Y*AH)/(1+b*G Y*A)
def feasible (p : Weights) (g t b Y : ℝ) : Prop :=
  Y ∈ Icc 0 t ∧ b*(∫ u in (0:ℝ)..Y, p.L u) ≤ g ∧
  (∫ y in (0:ℝ)..Y, 1/ζ p.L b Y y) ≤ t
def contributionBound (p : Weights) (ρ : Fn) (t Y : ℝ) :=
  ρ t*K p p.L (ρ t) Y - ρ t*p.L Y*(∫ x in (0:ℝ)..t, p.ω x*(ρ x-ρ t))

end Sharp.Windows
