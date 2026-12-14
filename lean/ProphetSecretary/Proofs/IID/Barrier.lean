module

public import ProphetSecretary.Proofs.IID.UpperCut

/-! Integer polynomials in a normalized time variable between zero and one.
The scale is divisible by the denominators of the input polynomials, their
primitives, all rates and every time endpoint. Supplied Taylor polynomials
are candidates only. -/
@[expose] public section
namespace Sharp.IID.Upper.Barrier

def D : ℕ := B*M*10^31
noncomputable def num (a : ℤ) := (a:ℝ)/D
noncomputable def readP (p : Coeffs) (x : ℝ) := val p x / D

def subP (p q : Coeffs) := plus p (scale (-1) q)

def top : Coeffs → ℤ
  | [] => 0
  | a::p => a + max 0 (top p)

def clip : ℕ → Coeffs → Coeffs
  | 0, p => [top p]
  | _+1, [] => []
  | n+1, a::p => a::clip n p

def roundUp (p : Coeffs) := p.map (fun x => -((-x)/(D:ℤ)))
def prod (p q : Coeffs) := roundUp (times p q)
def mulUp (p q : Coeffs) := roundUp (clip 18 (times p q))
def mulDown (p q : Coeffs) := scale (-1) (mulUp p (scale (-1) q))

def composeUp (z : Coeffs) : Coeffs → Coeffs
  | [] => []
  | [a] => [a]
  | a::b::p => plus [a] (mulUp z (composeUp z (b::p)))

def composeDown (z : Coeffs) : Coeffs → Coeffs
  | [] => []
  | [a] => [a]
  | a::b::p => plus [a] (mulDown z (composeDown z (b::p)))

def mark (f : Coeffs) := scale ((size*M*10^31:ℕ):ℤ) f
def area (f : Coeffs) := scale ((size*10^31:ℕ):ℤ) (primitive f)
def lenZ (l r : ℕ) : ℤ := ((len l r*M*10^31:ℕ):ℤ)

theorem posD : 0 < (D:ℝ) := Nat.cast_pos.mpr (by
  unfold D
  exact Nat.mul_pos (Nat.mul_pos (Nat.cast_pos.mp B_pos) (Nat.cast_pos.mp M_pos)) (by decide))

end Sharp.IID.Upper.Barrier
