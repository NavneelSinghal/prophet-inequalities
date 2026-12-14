module

public import ProphetSecretary.Proofs.Games.TrialOperator
public import ProphetSecretary.Proofs.Games.TrialMeas
public import ProphetSecretary.Proofs.Games.FlowDeriv

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Trial
open Flow Next
variable {G : Game} {B K s : ℝ} {S : State} {p f : Field}

/-- The trial source is withheld for decisions, then removed from the state
at which the trial pays. -/
def plus : ℕ → State → State
  | 0, S => S
  | i+1, S => insert i S

def price (R : Game) (j : ℕ) : Field :=
  fun S t => R.v (plus j S) (max 0 (min 1 t))

def fee (F : Game) (g : ℝ → ℝ) : Field :=
  fun S t => g (F.v S (max 0 (min 1 t)))

def pay (G R F : Game) (j : ℕ) (g : ℝ → ℝ) :=
  ∫ w, ∫ t, if R.H j t w then g (F.W j t w) else 0 ∂uniform ∂G.sample

def scale : ℕ → ℝ → ℝ
  | 0, _ => 1
  | _+1, s => s

def diff (F G : Game) (j : ℕ) : Field :=
  fun S t => scale j t * (continuation F (plus j S) t - continuation G (plus j S) t)

theorem price_at (R : Game) (j : ℕ) (S : State) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    price R j S t = continuation R (plus j S) t := by
  simp [price,continuation, min_eq_right ht.2,max_eq_right ht.1]

theorem fee_at (F : Game) (g : ℝ → ℝ) (S : State) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    fee F g S t = g (continuation F S t) := by
  simp [fee,continuation, min_eq_right ht.2,max_eq_right ht.1]

end Sharp.PS.Trial
