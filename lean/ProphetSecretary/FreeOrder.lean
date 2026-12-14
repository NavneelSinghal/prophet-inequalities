module

public import ProphetSecretary.Model

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.FO

def kernelP (g t : ℝ) := g / (1 - g*t)
def t₀ (r : ℝ) := 1 - (1+r)*exp (-r)
def J (g : ℝ) := ∫ r in Ioi (0 : ℝ), exp (-r) * kernelP g (t₀ r)
def root := sInf {g ∈ Ioo (0 : ℝ) 1 | J g = 1}

variable {n : ℕ}
def Regular (X : Family n) : Prop :=
  2 ≤ n ∧ Valid X ∧ ∀ i, ∃ f : ℝ → ℝ, Measurable f ∧ (∀ x > 0, 0 < f x) ∧
    X i = (volume.restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (f x))

def Speeds (a : Fin n → ℝ) := (∀ i, 0 < a i) ∧ ∑ i, a i = 1
def q (a : Fin n → ℝ) := ∑ i, (a i)^2
def πwin (X : Family n) (i : Fin n) (p : ℝ) : ℝ :=
  if p ≤ 0 then 1 else if 1 ≤ p then 0 else
    ∏ j ∈ Finset.univ.erase i, (X j).real (Iic (quantile (X i) (1-p)))
def Cᵢ (X : Family n) (i : Fin n) (b : ℝ) := ∫ p in (0:ℝ)..b, πwin X i p
def curve (X : Family n) (a : Fin n → ℝ) (r : ℝ) := ∑ i, Cᵢ X i (a i*r)
def T (X : Family n) (a : Fin n → ℝ) (r : ℝ) :=
  ∑ i, (Cᵢ X i (a i*r) - a i*r*πwin X i (a i*r))

/-- The probability measure −dφᵢ, by inverse transform of 1−φᵢ. -/
def dropLaw (X : Family n) (a : Fin n → ℝ) (i : Fin n) : Law :=
  uniform.map (fun u => sInf {r : ℝ | 0 ≤ r ∧ u ≤ 1 - πwin X i (a i*r)})
def hazard (X : Family n) (g : ℝ) (a : Fin n → ℝ) (i : Fin n) (r : ℝ) :=
  ∫ u in Icc 0 r, kernelP g (T X a u) * (a i*u) ∂dropLaw X a i
def load (X : Family n) (g : ℝ) (a : Fin n → ℝ) (i : Fin n) :=
  ∫ r, kernelP g (T X a r) * exp (-hazard X g a i r) ∂dropLaw X a i

def dual (F : ℝ → ℝ) (t : ℝ) : ℝ := ⨆ z : Ioi (0:ℝ), (F z - t) / z.val
def Z (X : Family n) (a : Fin n → ℝ) (t : ℝ) :=
  (dual (curve X a) t - dual (fun r => 1-exp (-r)) t) / q a
def cellExpr (r z : ℝ) :=
  let u := min (0.1*z) 1
  z*exp (-z)*(1/2+u/3+u^2/6) - 100*(exp (-z)+(z-1-r)*exp (-r))/z

/-- Grid has m finite intervals and one final unbounded interval. -/
structure Grid where
  m : ℕ
  x : ℕ → ℝ
  start : x 0 = 0
  inc : StrictMonoOn x (Iic m)

def Grid.cell (g : Grid) (i : ℕ) :=
  {z : ℝ | g.x i ≤ z ∧ (i < g.m → z ≤ g.x (i+1))}
def prefixMax (A : ℕ → ℕ → ℝ) (i j : ℕ) := sSup (A i '' Iic j)
def slack (X : Family n) (a : Fin n → ℝ) (r z : Grid) (A : ℕ → ℕ → ℝ) :=
  ∫ t in (0:ℝ)..1, (kernelP root t)^2 *
    (prefixMax A (sSup {i : ℕ | i ≤ r.m ∧ t₀ (r.x i) ≤ t}) z.m - Z X a t)

structure Polygon extends Grid where
  F : ℝ → ℝ
  last : 1 ≤ x m
  zero : F 0 = 0
  flat : ∀ t ≥ x m, F t = 1
  affine : ∀ i < m, ∀ u ∈ Icc (0:ℝ) 1,
    F ((1-u)*x i + u*x (i+1)) = (1-u)*F (x i)+u*F (x (i+1))
  slopes : ∀ i < m, F (x (i+1))-F (x i) ∈ Icc 0 (x (i+1)-x i)
  concave : ∀ x ≥ (0:ℝ), ∀ y ≥ (0:ℝ), ∀ u ∈ Icc (0:ℝ) 1,
    (1-u)*F x+u*F y ≤ F ((1-u)*x+u*y)

structure LocalScore where
  a : ℝ
  B : ℝ
  cost : ℝ
  y : ℝ → ℝ
  ha : a ∈ Ioo 0 1
  hB : 0 ≤ B
  hc : cost ∈ Ioc 0 1
  hy : MapsTo y (Ici 0) (Icc 0 1)
  anti : AntitoneOn y (Ici 0)

def LocalScore.f (p : LocalScore) (x t : ℝ) :=
  let ρ := if x = 0 then 1-p.y 0 else 1-(∫ w in (0:ℝ)..x, p.y w)/x
  ∫ u in (0:ℝ)..t, kernelP p.a u * (1+p.B*(1-p.y x-p.cost*(1-p.a*u)) *
    ind (ρ > p.cost*(1-p.a*u)))

namespace Polygon
variable (g : Polygon)
def width (i j : ℕ) := g.x j - g.x i
def ht (i j : ℕ) := (g.F (g.x j)-g.F (g.x i)) / g.width i j
def block (p : LocalScore) (i j : ℕ) (t : ℝ) := ∫ x in g.x i..g.x j, p.f x t
def correction (p : LocalScore) (i j k l r : ℕ) :=
  g.block p k (k+1) (g.ht l r) - g.block p k (k+1) (g.ht i j) -
    g.width k (k+1) * (g.block p l r (g.ht l r) - g.block p l r (g.ht i j)) / g.width l r
def S (p : LocalScore) (i j : ℕ) :=
  let δ := if j = i+1 then 0 else max 0 (max (g.correction p i j (j-1) i (j-1))
    (g.correction p i j i (i+1) j))
  let v := g.block p i j (g.ht i j) + δ
  let X := g.x g.m
  let tail := (1+p.B)*X*(-log (1-p.a/X)) - p.B*p.cost*p.a
  if j = g.m then max v ((1-g.F (g.x i))*tail) else v
end Polygon

end Sharp.FO
