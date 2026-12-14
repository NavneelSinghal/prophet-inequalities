module

public import ProphetSecretary.Proofs.Games.Trial

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Trial
open Flow Next
variable {G : Game} {B K s : ℝ} {S : State} {p f : Field}

/-- The probability of no arrival before the proposed first observation.
T is the set remaining after that observation. -/
def density (G : Game) (T : State) (s t : ℝ) :=
  (1-t)^T.card * exp (-(s*G.ν.real univ)*t)

def jump (G : Game) (p d : Field) (T : State) (s : ℝ) (z : ℝ × ℝ) :=
  density G T s z.1 *
    (if z.2 ≤ p T (s*(1-z.1)) then d T (s*(1-z.1)) else 0)

def sourceTerm (G : Game) (f : Field) (S : State) (s : ℝ) :=
  s * ∫ t, density G S s t * f S (s*(1-t)) ∂uniform

def step (G : Game) (p f d : Field) (S : State) (s : ℝ) :=
  sourceTerm G f S s +
    (∫ z, jump G p d S s z ∂uniform.prod (ENNReal.ofReal s • G.ν)) +
      ∑ i ∈ S, ∫ z, jump G p d (S.erase i) s z ∂uniform.prod (G.law i)

def Good (G : Game) (p d : Field) (S : State) (s : ℝ) : Prop :=
  Integrable (jump G p d S s) (uniform.prod (ENNReal.ofReal s • G.ν)) ∧
  ∀ i ∈ S, Integrable (jump G p d (S.erase i) s) (uniform.prod (G.law i))

def value (G : Game) (p f : Field) : Field := fun S s => s * expTest G p f S s

theorem drop_zero (S : State) : drop S 0 = S := by simp [drop]
theorem drop_succ (S : State) (i : ℕ) : drop S (i+1) = S.erase i := by
  ext
  simp [drop,and_comm]

end Sharp.PS.Trial
