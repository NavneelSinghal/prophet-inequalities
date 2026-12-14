module

public import ProphetSecretary.Proofs.Windows.StripLivePiece
public import ProphetSecretary.Proofs.Windows.StripUpdate
public import ProphetSecretary.Proofs.Windows.StripMidpoint

/-! Rational data for the initial window polygons. The arithmetic
witnesses are untrusted. Numerical checks use rational arithmetic and
outward rounded bounds for the two transcendental functions. -/

@[expose] public section
open Real Set
namespace Sharp.Windows.Strip.Exact

structure Node where
  y : ℚ
  b : ℚ
  M : ℚ
  k : ℚ
  H : ℚ
  A : ℚ
  e : ℕ → ℚ

namespace Node
variable (n : Node)

def Shape : Prop := Potential.Shape n.y n.b n.M n.k n.H n.A
def Samples (g : ℝ) (U Uc : Fn) : Prop :=
  Strip.Samples g n.y U Uc (fun j => (n.e j : ℝ))

def slope (r : ℚ) : ℚ :=
  if r ≤ n.k then 1-n.y/n.k+n.A*(r-n.k) else 1-n.y/r

theorem slope_cast (r : ℚ) :
    (n.slope r : ℝ) = Potential.slope n.y n.k n.A r := by
  simp only [slope,Potential.slope,Potential.p,Rat.cast_le]
  split <;> push_cast <;> rfl

noncomputable def P (r : ℚ) := Potential.P n.y n.k n.H n.A r
noncomputable def Q (r : ℚ) := Potential.Q n.y n.b n.k n.H n.A r

end Node
end Sharp.Windows.Strip.Exact
