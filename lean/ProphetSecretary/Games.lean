module

public import ProphetSecretary.Model
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Poisson.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp

/-! Each label has an independent uniform clock and an independent mark. Stream
points are sampled in disjoint mark bands of finite intensity. Only the time,
source and amount are observable. The band and array indices are private to the
sampler. Clocks are fractions of the current horizon. -/

abbrev Event := ℝ × ℕ × ℝ
abbrev Batch := ℕ × (ℕ → ℝ × ℝ)
abbrev Sample := (ℕ → ℝ × ℝ) × (ℕ → Batch)
abbrev Policy := ℝ → Set Event → Event → Prop

def band : ℕ → Set ℝ
  | 0 => {0}
  | 1 => Ioi 1
  | n+2 => Ioc (1/((n:ℝ)+2)) (1/((n:ℝ)+1))

def normalize (μ : Law) : Law :=
  if μ univ = 0 then Measure.dirac 0 else (μ univ)⁻¹ • μ

def batchLaw (ν : Law) : Measure Batch :=
  (ProbabilityTheory.poissonMeasure (ν univ).toNNReal).prod
    (Measure.infinitePi fun _ : ℕ => uniform.prod (normalize ν))

def cloud (b : Batch) : Set (ℝ × ℝ) := b.2 '' {k | k < b.1}
def stream (ω : Sample) : Set (ℝ × ℝ) := ⋃ k, cloud (ω.2 k)
def expiry : Event := (2, 0, 0)
def elapsed (e : Event) := min 1 e.1
/-- Policies are evaluated on all sample arrays. Only clocks in [0,1] occur
almost surely. Keep the continuation arguments in that interval everywhere. -/
def remaining (e : Event) := max 0 (min 1 (1-e.1))
def amount (e : Event) := e.2.2
def source (e : Event) := e.2.1

def eligible (r : Policy) (u : ℝ) (E : Set Event) : Set Event :=
  {e ∈ E | r u {b ∈ E | b.1 < e.1} e}

def firstIn (E : Set Event) (e : Event) : Prop :=
  e ∈ E ∧ ∀ b ∈ E, e.1 ≤ b.1

/-- Ties of distinct clocks have probability zero. Specify a deterministic
fallback on ties and when there is no least acceptable time. -/
def first (E : Set Event) : Event :=
  if h : ∃! e, firstIn E e then h.exists.choose else expiry

def maximum (E : Set Event) : ℝ := sSup (insert 0 (amount '' E))

structure Game where
  active : Set ℕ
  law : ℕ → Law
  ν : Law
  J : ℝ
  bonus : ℝ := 0

namespace Game
variable (G : Game)

def sample : Measure Sample :=
  (Measure.infinitePi (fun i : ℕ => uniform.prod
    (if i ∈ G.active then G.law i else Measure.dirac 0))).prod
    (Measure.infinitePi fun k : ℕ => batchLaw (G.ν.restrict (band k)))

def events (ω : Sample) : Set Event :=
  (fun i => ((ω.1 i).1, i+1, (ω.1 i).2)) '' G.active ∪
  (fun p : ℝ × ℝ => (p.1, 0, p.2)) '' stream ω

def M (ω : Sample) := maximum (G.events ω)
def P := G.J + ∫ ω, G.M ω ∂G.sample
def play (r : Policy) (z : ℝ × Sample) := first (eligible r z.1 (G.events z.2))

/-- Require measurable decisions at each actual offer. This rules out
clairvoyance via nonmeasurable histories. An infinite descending sequence
of acceptable times without a first element cannot serve as a stopping rule. -/
def Legal (r : Policy) : Prop :=
  Measurable (G.play r) ∧
  (∀ e : Sample → Event, Measurable e →
    MeasurableSet {z : ℝ × Sample | e z.2 ∈ eligible r z.1 (G.events z.2)}) ∧
  ∀ᵐ z ∂uniform.prod G.sample, let E := eligible r z.1 (G.events z.2)
                              E.Nonempty → ∃ e, firstIn E e

def score (e : Event) := amount e + G.J * elapsed e + G.bonus * ind (e = expiry)
def value (r : Policy) := ∫ z, G.score (G.play r z) ∂uniform.prod G.sample
def V : ℝ := sSup {v | ∃ r, G.Legal r ∧ v = G.value r}

def intensity : Law := G.ν + Measure.sum (fun i : ℕ =>
  if i ∈ G.active then (G.law i).restrict (Ioi 0) else 0)

def bounded (B : ℝ) : Prop := 0 ≤ B ∧ 0 ≤ G.J ∧
  (∀ i ∈ G.active, Offer (G.law i) ∧ ∀ᵐ x ∂G.law i, x ≤ B) ∧
  (∀ᵐ x ∂G.ν, x ∈ Icc 0 B) ∧ G.ν {0} < ⊤ ∧ ∀ x : ℝ, 0 < x → G.intensity (Ioi x) < ⊤

def Enlarged := (∃ B, G.bounded B) ∧ G.bonus = 0 ∧ G.ν {0} = 0
def count (x : ℝ) := G.intensity.real (Ioi x)
def finiteCount := G.intensity (Ioi 0) < ⊤
/-- Here we only need the extremal games with positive running reward,
as assumed in the calibration and selection lemmas. -/
def Extremal := G.Enlarged ∧ 0 < G.J ∧ G.V = c * G.P
def subset (S : Set ℕ) (s : ℝ) : Game :=
  { G with active := G.active ∩ S, J := s * G.J, ν := ENNReal.ofReal s • G.ν }
def v (S : Set ℕ) (s : ℝ) := (G.subset S s).V

/-- All source indices below use zero for the stream and i+1 for label i. -/
def indices : Set ℕ := insert 0 (Nat.succ '' G.active)
def marks : ℕ → Law | 0 => G.ν | i+1 => G.law i
def without (j : ℕ) := {G with active := {i ∈ G.active | i+1 ≠ j}}
def pending (ω : Sample) (t : ℝ) := {i ∈ G.active | t < (ω.1 i).1}
def rivals (j : ℕ) (ω : Sample) := maximum {e ∈ G.events ω | j = 0 ∨ source e ≠ j}
def price (E : Set Event) (e : Event) : ℝ :=
  G.v {i ∈ G.active | i+1 ≠ source e ∧ ∀ b ∈ E, source b ≠ i+1} (remaining e)
def optimal : Policy := fun _ E e => G.price E e < amount e
def picked (ω : Sample) := G.play G.optimal (0,ω)
def H (j : ℕ) (t : ℝ) (ω : Sample) : Prop :=
  ∀ e ∈ eligible G.optimal 0 {e ∈ G.events ω | j = 0 ∨ source e ≠ j}, t ≤ e.1
def W (j : ℕ) (t : ℝ) (ω : Sample) := G.v ((G.without j).pending ω t) (1-t)
def α (j : ℕ) := prob G.sample (G.H j 1)
def R (j : ℕ) (x : ℝ) := ∫ ω, ∫ t in (0:ℝ)..1,
  ind (G.H j t ω ∧ G.W j t ω < x) ∂volume ∂G.sample
def A (j : ℕ) (x : ℝ) := ∫ ω, ∫ t in (0:ℝ)..1,
  ind (G.H j t ω) * pos (x-G.W j t ω) ∂volume ∂G.sample
def excess (j : ℕ) (x : ℝ) := ∫ ω, pos (x-G.rivals j ω) ∂G.sample
def gap (j : ℕ) (x : ℝ) := G.A j x - c * G.excess j x
def expiryProb := prob G.sample (fun ω => G.picked ω = expiry)
def duration := ∫ ω, elapsed (G.picked ω) ∂G.sample
end Game

def restricted (d : ℝ) (ν : Law) (J : ℝ := 0) : Game :=
  ⟨{0}, fun _ => Measure.dirac d, ν, J, 0⟩

def maxLaw (ν : Law) : Law :=
  (batchLaw ν).map (fun b => sSup (insert 0 (Prod.snd '' cloud b)))

def supports (μ : Law) (x : ℝ) : Prop := ∀ ε : ℝ, 0 < ε → 0 < μ (Ioo (x-ε) (x+ε))

end Sharp
