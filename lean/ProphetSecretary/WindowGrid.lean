module

public import ProphetSecretary.Windows

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows

def residual (p : Weights) (ρ Y : Fn) (cutoff : ℝ) :=
  ∫ t in (0:ℝ)..1, contributionBound p ρ t (Y t) -
    ind (t < cutoff)*ρ t*K p p.L (ρ t) (Y t) -
    (∫ v in (1-ρ t)..1, p.Z (t*v))

structure Test where
  p : Weights
  g : ℝ
  β : ℝ
  q₀ : ℝ
  q₁ : ℝ
  star : ℝ
  m : ℕ
  n : ℕ
  hlow : ℕ → ℝ
  pmin : ℝ
  upperK : ℕ → ℕ → ℝ
  lowerL : ℕ → ℕ → ℝ

namespace Test
variable (a : Test)
def t (i : ℕ) := (i:ℝ)/a.m
def u (j : ℕ) := (j:ℝ)/a.n
def b (i : ℕ) := ∫ x in a.t i..a.t (i+1), a.p.ω x
def permit (D : Bool) (i j : ℕ) :=
  j ≤ a.n ∧ if D then
    (a.t (i+1) ≤ a.q₀ → j = a.n) ∧
    (a.q₁ ≤ a.t i → j ≤ ⌈a.n*(1-max a.pmin (a.hlow i))⌉₊)
  else j ≤ ⌈a.n*(1-max a.q₀ (a.hlow i))⌉₊
def allowed (D : Bool) (v : ℕ → ℕ) :=
  AntitoneOn v (Iio a.m) ∧ ∀ i < a.m, a.permit D i (v i)
def charge (D : Bool) (i j : ℕ) :=
  let v := a.u j
  if j = 0 then 0 else
    (if D ∧ a.t (i+1) ≤ a.star then 0 else v*a.upperK i j) -
    (∫ w in (1-v)..1, a.p.Z (a.t i*w))
def debit (i j : ℕ) := if j = 0 then 0 else a.lowerL i j * a.u j
def total (D : Bool) (v : ℕ → ℕ) :=
  (∑ i ∈ Finset.range a.m, (a.charge D i (v i) - a.debit i (v i) *
    ∑ j ∈ Finset.range i, a.b j * (a.u (v j) - a.u (v i)))) / a.m
def valid : Prop :=
  0 < a.m ∧ 0 < a.n ∧ a.g ∈ Ioo 0 1 ∧ a.p.valid a.g ∧
  a.star ∈ Icc 0 a.q₀ ∧ a.q₀ ∈ Icc 0 a.q₁ ∧ a.q₁ ≤ 1 ∧
  (∃ i ≤ a.m, a.star = a.t i) ∧ a.pmin ∈ Icc 0 (a.β*a.q₀) ∧
  (∀ x ∈ unit, a.g ≤ a.p.L x ∧ a.p.L x ≤ a.p.U x) ∧
  ∀ i < a.m, a.hlow i ∈ Icc 0 (h (a.t i)) ∧
    (∃ w, ∀ x ∈ Ioo (a.t i) (a.t (i+1)), a.p.ω x = w) ∧
    ∀ j ∈ Finset.Icc 1 a.n, ∀ t ∈ Icc (a.t i) (a.t (i+1)),
      ∀ b ∈ Icc (a.u (j-1)) 1, ∀ Y, feasible a.p a.g t b Y →
        K a.p a.p.L b Y ≤ a.upperK i j ∧ a.lowerL i j ∈ Icc 0 (a.p.L Y)

def earlier (i : ℕ) := ∑ j ∈ Finset.range i, a.b j
def nextMean (i : ℕ) (u r : ℝ) :=
  if a.earlier i + a.b i = 0 then u else
    u+(r-u)*a.earlier i/(a.earlier i+a.b i)

/-- Upper solutions of the backwards recurrence. Each row is affine in
the stored mean between the two states r = v and r = 1. -/
def dp (D : Bool) (bound : ℝ) : Prop :=
  ∃ R : ℕ → ℕ → Fn,
    (∀ i ≤ a.m, ∀ j ≤ a.n, ∀ r ∈ Icc (a.u j) 1,
      R i j r = R i j (a.u j) + (r-a.u j)/(1-a.u j)*(R i j 1-R i j (a.u j))) ∧
    (∀ j ≤ a.n, ∀ r ∈ Icc (a.u j) 1, R a.m j r = 0) ∧
    (∀ i < a.m, ∀ j ≤ a.n, ∀ k ≤ j, a.permit D i k →
      ∀ r ∈ Icc (a.u j) 1, a.charge D i k - a.debit i k * a.earlier i * (r-a.u k) +
        R (i+1) k (a.nextMean i (a.u k) r) ≤ R i j r) ∧ R 0 a.n 1/a.m ≤ bound

def baseCost := ∫ y in (0:ℝ)..1, a.p.U y + a.p.W y *
  (1/a.p.U y - 1/a.g + (1-y+y*log y)) - a.p.χ y*(a.p.U y-a.p.L y)
def kernel (G : Fn) (Y v : ℝ) :=
  if v ≤ Y then ∫ y in (0:ℝ)..v, (K a.p G 1 Y-a.p.H y)/(ζ G 1 Y y)^2 else 0
def covers (q : ℝ) (F : Fn) :=
  q ∈ Icc a.q₀ a.q₁ ∧ a.p.between a.g F ∧
  ∀ θ ∈ unit, ∀ u : Cut, u.solves (fun _ => 1) (a.p.interp F θ) a.star →
    ∀ᵐ v ∂uniform, a.p.χ v ≤ a.kernel (a.p.interp F θ) (u.Y a.star) v
def certified : Prop :=
  a.valid ∧ a.m = 4000 ∧ a.n = 1000 ∧ a.dp false 0 ∧
  ∃ (d : ℝ) (u : Cut), a.dp true d ∧ u.solves (fun _ => 1) a.p.L a.star ∧
    (∀ ρ Y : Fn, ∀ q ∈ Icc a.q₀ a.q₁, caps true q a.β ρ →
      Measurable Y → (∀ t ∈ unit, feasible a.p a.g t (ρ t) (Y t)) →
      residual a.p ρ Y a.star ≤ d) ∧
    a.baseCost + (∫ x in (0:ℝ)..a.star, a.p.H (u.Y x)) +
      (∫ r in (0:ℝ)..1, -log r*a.p.ℓ r) + d ≤
      if a.g = 0.72 then 0.999598300 else 0.999999115
end Test

def target (g q β : ℝ) : Prop :=
  (g = 0.72 ∧ q ∈ Ioo 0 1 ∧ β = 0) ∨
  (g = 0.72263539 ∧ q ∈ Ioc 0 0.52205 ∧ β = if q < 0.25 then 0 else 0.45)

end Sharp.Windows
