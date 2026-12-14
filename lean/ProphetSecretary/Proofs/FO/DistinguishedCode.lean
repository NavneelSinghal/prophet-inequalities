module

public import ProphetSecretary.Proofs.FO.LargeNode
public import ProphetSecretary.Proofs.FO.LargeLogDefs

/-! Integer checks for the tangent intercepts and the uniform moment.
These use the units and rounding directions of large.py:155–185.
We move the negative terms to the right in the final integer inequality. -/

@[expose] public section

namespace Sharp.FO.Large
namespace Constants

def ceil (a b : ℕ) := (a+b-1)/b

def arg (B y : ℕ) := ceil (B*y) (scale+B)

def Kcell (B : ℕ) (l r : Node) :=
  let u := arg B l.y
  (r.x-l.x)*(scale+B)*(u*scale-(scale-u)*loss u)

def Mcell (d v : ℕ) (l r : Node) :=
  (r.x-l.x)*l.y^2*(3*(scale-d)*scale+2*v*l.y)

def sumCells (N : ℕ → Node) (f : Node → Node → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => sumCells N f i + f (N i) (N (i+1))

def cellCheck (B : ℕ) (l r : Node) : Bool :=
  Nat.ble l.y scale && Nat.ble r.y l.y &&
  Nat.ble (arg B l.y) (940*step) &&
  Nat.beq r.P (l.P + (r.x-l.x)*(scale-l.y))

def cellsCheck (N : ℕ → Node) (B : ℕ) : ℕ → Bool
  | 0 => Nat.beq (N 0).P 0
  | i+1 => cellCheck B (N i) (N (i+1)) && cellsCheck N B i

def integral (N : ℕ → Node) (m d v : ℕ) :=
  ceil (sumCells N (Mcell d v) m) (3*(scale-d+2*v))

def base (c : ℕ) := (scale^2-c*A)*scale^2

def tauLower (N : ℕ → Node) (m d v c : ℕ) :=
  2*(base c - integral N m d v)

end Constants

open Constants in
def constCheck (N : ℕ → Node) (m d v B c : ℕ) : Bool :=
  Nat.beq (N m).D 0 && Nat.beq (N m).y 0 &&
  cellsCheck N B m &&
  Nat.ble (integral N m d v) (base c) &&
  Nat.ble (10^6 * (sumCells N (Kcell B) m + (N 0).D) + 4*one + 1)
    (10^6 * (one + B*d*(scale^2-c*A) + tauLower N m d v c*v/scale))

end Sharp.FO.Large
