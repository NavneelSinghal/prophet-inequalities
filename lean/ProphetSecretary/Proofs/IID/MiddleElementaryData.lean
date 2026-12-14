module

public import ProphetSecretary.Proofs.IID.MiddleNumbers

/-! Exact series numerators for signed fixed-point endpoints. Multiplying
the first n terms by d^n n! clears every denominator. Only the final
division is rounded. One unit in each direction covers the analytic tail. -/
@[expose] public section
namespace Sharp.IID.Middle.Q

def seriesDen (d : ℤ) (n : ℕ) : ℤ := d^n * n.factorial

def expNum (a d : ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => (expNum a d n + a^n) * d * (n+1:ℕ)

/-- For w = a/d, use log(1+w) - log(1-w). The even powers cancel.
The factorial factor is the same one as in the exponential denominator. -/
def logNum (a d : ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => logNum a d n * d * (n+1:ℕ) +
      (if n % 2 = 0 then 2 * a^(n+1) * (n.factorial:ℤ) else 0)

def expOK (a : Q) : Bool := decide (-scale ≤ a.lo) && decide (a.hi ≤ scale)
def logOK (a : Q) : Bool := decide (3*scale ≤ 5*a.lo) && decide (a.hi ≤ scale)

def ex (a : Q) : Q :=
  let d := seriesDen scale 37
  ⟨scale * expNum a.lo scale 37 / d - 1, ceil (scale * expNum a.hi scale 37) d + 1⟩

def ln (a : Q) : Q :=
  let l := a.lo + scale
  let u := a.hi + scale
  ⟨scale * logNum (a.lo-scale) l 67 / seriesDen l 67 - 1,
    ceil (scale * logNum (a.hi-scale) u 67) (seriesDen u 67) + 1⟩

end Sharp.IID.Middle.Q
