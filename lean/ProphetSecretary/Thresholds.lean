module

public import ProphetSecretary.Windows
public import ProphetSecretary.Trials

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Fixed

abbrev Fn := ℝ → ℝ
def success (k : ℝ) := 1-exp (-k)
def odds (k : ℝ) := exp k-1
def u (l a : ℝ) := (exp (l*a)-1)/l
def Hcap (l d : ℝ) := (0.723-0.277*d)/(1-0.723*success l)
def cap (l a z : ℝ) := Hcap l (max (0.72*exp (-l)) (u l a/(1-l*z)))
def directRange (l a : ℝ) :=
  (l ∈ Icc 0.04 0.455 ∧ (a ∈ Icc 0.1 0.565 ∨ a ∈ Icc 0.64 0.9)) ∨
  (l ∈ Icc 0.455 0.65 ∧ a ∈ Icc 0.1 0.9)
def centralRange (l a : ℝ) := l ∈ Icc 0.04 0.455 ∧ a ∈ Icc 0.5 0.64
def I (l s : ℝ) := (1-exp (-l*s))/l

structure Schedule where
  α : ℝ
  U : Fn
  v : Fn

def affine (l a : ℝ) : Schedule :=
  ⟨a, fun s => let t := pos (s-a)
               (s-I l s + I l t - t*exp (-l*t))/(s*l), fun s => I l (s-a)⟩

namespace Schedule
variable (p : Schedule)
def r (x : ℝ) := ∫ s in (0:ℝ)..1, ind (p.U s < x)
def h (x : ℝ) := ∫ s in (0:ℝ)..1, ind (p.v s < x)
/-- z is the time remaining at the distinguished clock. t is elapsed time. -/
def stop (z : ℝ) := if z ≤ p.α then 1-z else 1
def W (z t : ℝ) := if t < 1-z then p.U (1-t) else p.v (1-t)
def b (z t x : ℝ) := ∫ ξ in (0:ℝ)..t, ind (p.W z ξ < x)
def average (f : ℝ → ℝ → ℝ) := ∫ z in (0:ℝ)..1, ∫ t in (0:ℝ)..p.stop z, f z t
def totalLength (x z : ℝ) :=
  if z ≤ p.α then pos (p.r x-z) else max (p.r x) (min (p.h x) z)
def L (l k x : ℝ) :=
  let θ := 1/2+k/12
  p.average fun z t => pos (x-p.W z t) *
    (θ-p.b z t x + (1-exp (k-l))*pos (p.b z t x-θ))
def pair (l H x : ℝ) :=
  if 1/2 ≤ p.r x then 0 else
    l/240 + pos (H-x)*((1-p.α^2)/2*pos (1/2-p.h x) + pos (1/2-p.α)^2/4)
def streamPrices (d G : ℝ) (ν : Law) : Prop :=
  let R := restricted d ν 1
  p.U 0 = 0 ∧ p.v 0 = -d/G ∧
  ∀ s ∈ Ioc (0:ℝ) 1, d + G*p.U s = R.v {0} s ∧ d + G*p.v s = R.v ∅ s ∧
    (p.v s ≤ 0 ↔ s ≤ p.α)
end Schedule

def C₁ (l a x : ℝ) :=
  let L := (affine l a).totalLength x
  0.72*exp (-l) - (∫ z in (0:ℝ)..1, L z) + success l * (∫ z in (0:ℝ)..1, (L z)^2)/2

def reference (l a z : ℝ) :=
  0 < z ∧ C₁ l a z = 0 ∧ (affine l a).r z ∈ Ico a 1
def scale (l a z G : ℝ) :=
  let d := G*u l a
  max (0.72*exp (-l)) (u l a/(1-l*z)) ≤ d ∧
  G ∈ Icc (1/(1-l*z)) (max (1/(1-l*z)) (1+l*cap l a z))

def raised (l a z G : ℝ) (ν : Law) (p : Schedule) :=
  let d := G*u l a
  p.α = a ∧ ν univ < ⊤ ∧ ν.real univ = l ∧
  (∀ᵐ y ∂ν, d+G*z ≤ y) ∧ (∃ B, ∀ᵐ y ∂ν, y ≤ B) ∧
  G = 1 + (∫ y, y-d ∂ν) ∧ p.streamPrices d G ν

def Lstar (l a H : ℝ) :=
  let T := odds l
  let N := if 1/2 ≤ a then (1/a+T)*T else exp l*(l/a+T-l)
  max (1+(1/2+H)*T/(1-a)) (1+T/2+(a/2+H)*N)
def σ (a k : ℝ) := odds k * min (1/(1-a)) (1/a + odds k)
def astar (l a k : ℝ) :=
  let t := a/(1+(1-a)*odds k)
  exp (-l)*odds k^2/(2*success k*k) * min (t*(1-t)) (a*(1-a))

structure Tangent where
  w : ℝ
  weight : ℝ
def Tangent.valid (t : Tangent) (l a k : ℝ) :=
  0 ≤ t.w ∧ t.weight ∈ Icc 0 (astar l a k)
def Tangent.line (t : Tangent) (l a H G k : ℝ) (central : Bool) (x : ℝ) :=
  let w := t.w
  let η := if central then a*(1-(l-k)^2/12) else 0
  let ω := η*(l-k)
  t.weight * ((w*(2+ω)-w^2*σ a k)*x +
    (w*a*(1+2*ω/3)-w^2*(Lstar l a H-σ a k*H)+H*(l-k)*min (w*η) (w^2/a))/G)

def debit (l a G k : ℝ) (D : Fn) (t : Tangent) :=
  let p := affine l a
  let H := cap l a 0
  t.valid l a k ∧ Monotone (t.line l a H G k false) ∧
  ∀ x ∈ Icc (0:ℝ) 1, success k*(p.L l k x+p.pair l H x-t.line l a H G k false x) ≤ D x

def correction (l a ρ x : ℝ) :=
  let p := affine l a
  ∫ s in (0:ℝ)..1, exp (-ρ*(1-s))*(s*pos (p.U s-x)+(1-s)*pos (p.v s-x))
def direct (l a : ℝ) (D : Fn) :=
  let g : ℝ := 0.72263539
  (1-g)*u l a + (affine l a).U 1 - g +
    ∫ ρ in (0:ℝ)..l, ⨅ x : Icc (0:ℝ) 1, correction l a ρ x + g*success ρ*x.val-D x

end Sharp.Fixed
