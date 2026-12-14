module

public import ProphetSecretary.Games

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.IID

def lower : ℝ := 0.7226353826795860626343151147862
def upper : ℝ := 0.722635382679586062634315114799230706
def rounded : ℝ := 0.7226353826795860626343151148
def anchorRate : ℝ := 0.4071469833084699873
def f (z : ℝ) := if z = 0 then 1 else (1-exp (-z))/z

def poissonInput (d : ℝ) (ν : Law) : Prop :=
  0 ≤ d ∧ 0 < ν univ ∧ ν univ < ⊤ ∧ (∀ᵐ x ∂ν, 0 ≤ x) ∧ Integrable id ν
def CP := sInf {z : ℝ | ∃ d ν, poissonInput d ν ∧ 0 < (restricted d ν).P ∧
  z = (restricted d ν).V / (restricted d ν).P}
def reduce (d : ℝ) (μ : Law) := μ.map fun x => if d < x then x else 0
def reducedFinite (n : ℕ) := sInf {z : ℝ | ∃ (d : ℝ) (μ : Law), 0 ≤ d ∧ Offer μ ∧
  (∀ᵐ x ∂μ, x = 0 ∨ d < x) ∧ 0 < μ (Ioi d) ∧ 0 < prophet (anchored n d μ) ∧
  z = secretary (anchored n d μ) / prophet (anchored n d μ)}

structure Ranked where
  d : ℝ
  rate : ℝ
  x : ℝ → ℝ
  hd : 0 ≤ d
  hr : 0 < rate
  measurable : Measurable x
  anti : AntitoneOn x (Ioo 0 rate)
  higher : ∀ᵐ v ∂volume.restrict (Ioo 0 rate), d < x v
  finite : IntegrableOn x (Ioo 0 rate)

namespace Ranked
variable (I : Ranked)
def ranks : Law := volume.restrict (Ioo 0 I.rate)
def ν := I.ranks.map I.x
def game := restricted I.d I.ν
def ratio := I.game.V / I.game.P
def V (s : ℝ) := I.game.v ∅ s
def U (s : ℝ) := I.game.v {0} s
def W (s : ℝ) := s * I.U s
def equations (v w : ℝ → ℝ) : Prop :=
  v 0 = 0 ∧ w 0 = 0 ∧ ∀ s ∈ Icc (0:ℝ) 1,
    HasDerivWithinAt v (∫ z, pos (I.x z - v s) ∂I.ranks) (Icc 0 1) s ∧
    HasDerivWithinAt w ((∫ z, pos (s*I.x z - w s) ∂I.ranks) + max I.d (v s)) (Icc 0 1) s
def threshold : Policy := fun _ E e =>
  let s := remaining e
  if source e = 0 then (if ∃ b ∈ E, source b = 1 then I.V s else I.U s) ≤ amount e
  else I.V s ≤ I.d

/-- Insertion experiments use rank as the stream coordinate, with the
constant labelled 1. A fixed clock is supplied only through the observations. -/
def points (td : ℝ) (E : Set (ℝ × ℝ)) : Set Event :=
  insert (td,1,I.d) ((fun p : ℝ × ℝ => (p.1,0,p.2)) '' E)
def select (r : Policy) (td u : ℝ) (E : Set (ℝ × ℝ)) :=
  first (eligible r u (I.points td E))
def chosen (r : Policy) (z : ℝ × ℝ × Batch) :=
  I.select r z.1 z.2.1 (cloud z.2.2)
def legal (r : Policy) :=
  Measurable (I.chosen r) ∧ Measurable (fun z : (ℝ × ℝ × Batch) × (ℝ × ℝ) =>
    I.select r z.1.1 z.1.2.1 (insert z.2 (cloud z.1.2.2)))
def clocks (td : Option ℝ) : Law := td.elim uniform Measure.dirac
def draws (td : Option ℝ) := (clocks td).prod (uniform.prod (batchLaw I.ranks))
def inside (A : Set (ℝ × ℝ)) (e : Event) := e ≠ expiry ∧ source e = 0 ∧ (e.1,amount e) ∈ A
def acceptProb (r : Policy) (td : Option ℝ) (p : ℝ × ℝ) :=
  if p ∈ Ioo (0:ℝ) 1 ×ˢ Ioo 0 I.rate ∧ td ≠ some p.1 then
    prob (I.draws td) (fun z => I.select r z.1 z.2.1 (insert p (cloud z.2.2)) = (p.1,0,p.2))
  else 0
def ℓ (r : Policy) (v : ℝ) := ∫ t in (0:ℝ)..1, I.acceptProb r none (t,v)
def β (r : Policy) := prob (I.draws none) fun z => source (I.chosen r z) = 1
def miss (r : Policy) := prob (I.draws none) fun z => I.chosen r z = expiry
def L (r : Policy) (v : ℝ) :=
  prob (I.draws none) fun z => inside (Icc 0 1 ×ˢ Icc 0 v) (I.chosen r z)
def earn (r : Policy) := ∫ z,
  let e := I.chosen r z
  if e = expiry then 0 else if source e = 1 then I.d else I.x (amount e)
  ∂I.draws none
end Ranked

def infRates (s : Set ℝ) := sInf {z : ℝ | ∃ I : Ranked, I.rate ∈ s ∧ z = I.ratio}

/-- Auxiliary maximum variables of the LP are eliminated by taking their
least feasible values. Slot i : Fin K denotes the paper's slot i+1. -/
structure LP (K : ℕ) where
  y : Fin K → ℝ
  k : ℕ
  d : ℝ
  a : ℝ
  V : ℕ → ℝ
  U : ℕ → ℝ

namespace LP
variable {K : ℕ} (p : LP K)
def update (z : ℝ) := p.a + (∑ i, max (p.y i) z) / K
def feasible (n : ℕ) : Prop :=
  p.k ≤ K ∧ p.a ∈ Icc 0 1 ∧ p.d ∈ Icc 0 1 ∧ Monotone p.y ∧
  (∀ i, p.y i ∈ Icc 0 1 ∧ (i.val < p.k → p.y i ≤ p.d) ∧ (p.k ≤ i.val → p.d ≤ p.y i)) ∧
  p.V 0 = 0 ∧ p.U 0 = p.d ∧ p.U n ≤ 1 ∧
  ∀ j < n, p.update (p.V j) ≤ p.V (j+1) ∧
    ((j:ℝ)+1)*p.update (p.U j) + max p.d (p.V (j+1)) ≤ ((j:ℝ)+2)*p.U (j+1)
def objective (n : ℕ) := n*p.a + ((p.k : ℝ)/K)^n * p.d +
  ∑ i : Fin K, if p.k ≤ i.val then
    ((((i.val:ℝ)+1)/K)^n - ((i.val:ℝ)/K)^n) * p.y i else 0
end LP

def Ω (n K : ℕ) := sSup {z | ∃ p : LP K, p.feasible n ∧ z = p.objective n}
def RN (n : ℕ) := (Ω n (n^2))⁻¹
def rational (x : ℝ) : Prop := ∃ q : ℚ, (q : ℝ) = x

end Sharp.IID
