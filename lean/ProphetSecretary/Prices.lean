module

public import ProphetSecretary.Trials

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Prices

def high : ℝ := 0.72263539
def T₀ (l : ℝ) := ∫ u in (0:ℝ)..1, exp (-l*u)

/-- The scalar exclusion is independent of the existence of an extremizer.
In particular g is a variable ranging over the whole enclosure for c. -/
structure Data where
  l : ℝ
  g : ℝ
  d : ℝ
  a : ℝ
  b : ℝ
  θ : ℝ
  p : ℝ
  r : ℝ
  I : ℝ
  Mo : ℝ
  K : ℝ
  V : ℝ

namespace Data
variable (u : Data)
def q := exp (-u.l)
def w := 1-u.q
def z := u.w-u.r
def m := u.g*u.r
def db := u.d+u.θ*(u.b-u.d)
def lb := -log (1-u.z)
def σ (x : ℝ) := 2*pos (min x u.a-u.Mo)/(1+u.q)+pos (x-max u.a u.Mo)
def φ (x s : ℝ) :=
  if s = 0 then ind (x ≤ u.a) else pos (1 - pos (x-u.a)/(T₀ u.l*s))^2
def Z := (u.q*u.a+(1-u.q)*u.σ u.a/6)/(1+u.q)
def denLoss (x s : ℝ) :=
  let N := u.K-u.l*u.a
  let H := exp (-u.l/2)*(1+u.l^2/32)
  if x ≤ u.a then u.l*pos (u.a-x/2-s)+N +
    min (u.l*N/2) (u.l^2/2*pos ((u.V-u.a)/4-s))
  else (u.l*pos (u.a/2-H*s)+N)/H
def density (s : ℝ → ℝ) (x : ℝ) :=
  u.q * pos (1-u.denLoss x (s x)) * (1+u.φ x (s x)*(1-exp (-u.l*s x))/2)
def lowerTime (s : ℝ → ℝ) :=
  Measurable s ∧ ∀ x ∈ Ioo u.d u.b, s x ∈ Icc 0 (u.σ x)
def preMax := min (1-T₀ u.l) ((u.l-u.lb)*min (1/2) (2*(u.b-u.db)^2)+u.lb/2)
def loss (e : ℝ) := u.g*e+(pos (1/2-e)^2-2/3*pos (1/2-e)^3)/(1-u.z)
def comparison : Prop :=
  1/2-u.g+(1-u.g)*u.b ≤
    4*(u.b-u.db)^3/3*(u.l-u.I/(u.g*(u.b-u.d))-u.z-u.z^2/2) +
    u.z*max (u.loss 0) (u.loss (u.V-u.b)) -
    T₀ u.l/2 * pos (1-u.preMax-high+high*u.z)^2

def ranges : Prop :=
  u.l ∈ Icc 0.04 0.65 ∧ u.g ∈ Icc 0.72 high ∧ u.d < u.a ∧ u.a < u.b ∧
  u.r ∈ Ioc 0 u.w ∧ u.θ ∈ Ioo 0 1 ∧ u.p ∈ Ioc 0 (1-u.θ) ∧
  u.V ∈ Ioc 1.3606 (u.g*(1+u.w)/(2*(1-u.g))) ∧ u.b ≤ u.V ∧ u.db+1/2 ≤ u.V ∧
  u.g*u.q ≤ u.d ∧ u.σ u.d ≤ u.g ∧ u.σ u.b ≤ 1

def scalars : Prop :=
  u.I ∈ Icc (T₀ u.l*u.m^2/2) (u.m*(u.b-u.a)) ∧
  u.V ≤ u.g*(1+(1-u.z)*u.b)/(1-u.g*u.z) ∧
  u.Mo ∈ Icc (u.w*u.a) (u.z*u.V+u.r*u.b-u.I/u.g) ∧
  u.V ≤ (u.g*(1+u.q*u.db+u.r*u.b)-(1-u.θ)*u.I)/(1-u.g*u.z) ∧
  u.K ∈ Icc (u.l*u.a) (min (u.l*u.V)
    (min (u.Mo/T₀ u.l) (u.lb*u.V+(u.l-u.lb)*u.b-u.I/u.g))) ∧
  u.Mo ≤ u.K-(u.l-u.w)*u.a ∧
  sqrt (1+u.g*(u.q+u.r)^2/(1-u.g))-1 ≤ u.q*u.db+u.r*u.b-(1-u.θ)*u.I/u.g ∧
  (u.d ≤ 1 → ∀ δ ∈ Icc 0 (min u.d (1/2)), δ+u.l*(u.d+δ)/2 ≤ u.K →
    u.g*u.q ≤ u.d*(1-δ)+max u.d (1/2)*δ^2)

def densities : Prop := ∀ s, u.lowerTime s →
  (∫ x in u.d..u.b, u.density s x) ≤ u.m ∧
  (∫ x in u.d..u.b, (u.b-x)*u.density s x) ≤ u.I ∧
  ∀ ρ ≥ 0, (∀ᵐ x ∂volume.restrict (Ioo u.d u.a), ρ ≤ u.density s x) →
    1-(u.db-u.d)/((u.a-u.d)*(1+sqrt (T₀ u.l*ρ))) ≤ u.p

def trials : Prop :=
  (1-u.g)*u.a^2*(1-u.a/3)/(2*u.g*(u.a-u.d)*(1+0.22*(u.V-1))) ≤ u.p ∧
  u.g*u.p*u.q*(u.Z-(u.a-u.d)) ≤ 2*u.Z*pos (u.a-u.db)^2 ∧ u.comparison
end Data

def top (E : Normal) := sSup {x | supports E.D x}
def data (E : Normal) : Data :=
  let b := top E
  let θ := ((∫ y, y ∂E.D)-E.d)/(b-E.d)
  let I := ∫ x in E.d..b, E.G.R 1 x-E.G.R 1 E.d
  ⟨E.rate,c,E.d,E.a,b,θ,E.p,E.F b-E.q,I,E.Mo,E.KO,E.G.V⟩
def pre (E : Normal) := prob E.G.sample (fun ω => (E.G.picked ω).1 < (ω.1 0).1)

def price (G : Game) (s : ℝ) (ω : Sample) := G.v (G.pending ω (1-s)) s
def fail (G : Game) (S : Set ℕ) (s : ℝ) :=
  exp (-s*G.ν.real univ) * ∏' i : S, (G.law i).real {0}
def probLeft (G : Game) (s : ℝ) (ω : Sample) := fail G (G.pending ω (1-s)) s
def xi (G : Game) (q : ℝ) (f : ℝ → ℝ) :=
  ∫ ω, ∫ s in (0:ℝ)..1, q/probLeft G s ω * f (price G s ω) ∂volume ∂G.sample
def xiCDF (G : Game) (q x : ℝ) := xi G q (fun y => ind (y ≤ x))

/-- Keep labels 1 through n, since 0 is the distinguished label.
Insert one tail maximum and n slots for the stream. -/
def approx (E : Normal) (n : ℕ) : Game :=
  let O := E.ordinary
  let tail := {O with active := O.active ∩ Ioi n, ν := 0}
  let G := {O with active := insert 0 (O.active ∩ Iic n), ν := 0, law := Function.update O.law 0 (tail.sample.map tail.M)}
  G.slots n n O.ν

def coupling (G F : Game) (μ : Measure (Sample × Sample)) :=
  μ.map Prod.fst = G.sample ∧ μ.map Prod.snd = F.sample
def pathError (G F : Game) (s : ℝ) (μ : Measure (Sample × Sample)) :=
  ∫ z, |price G s z.1 - price F s z.2| + |probLeft G s z.1 - probLeft F s z.2| ∂μ

def cut (G : Game) (S : Set ℕ) (x : ℝ) := ∫ s in (0:ℝ)..1, ind (G.v S s < x)
def displacement (G : Game) (x : ℝ) (δ : ℕ → ℝ) : Prop :=
  ∀ i ∈ G.active, δ i ∈ Icc 0 1 ∧ ∀ S ⊆ G.active, i ∉ S →
    cut G S x-cut G (insert i S) x ≤ δ i
def success (G : Game) (i : ℕ) := (G.law i).real (Ioi 0)
def crossing (G : Game) (δ : ℕ → ℝ) (s : ℝ) :=
  ∏' i : G.active, (1-δ i + success G i/(1-success G i)*s)

def conditional (G : Game) (S : Set ℕ) (ξ : ℝ) (f : ℝ → ℝ) :=
  let F := G.subset S ξ
  ∫ s in (0:ℝ)..ξ, ∫ ω, let A := F.pending ω (1-s/ξ); f (G.v A s) / fail G A s ∂F.sample

end Sharp.Prices
