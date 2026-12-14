module

public import ProphetSecretary.Proofs.FO.LargeScale

/-! Integer implementation of free-order/supplement/large.py:50–69.
Each round processes one odd and the following even term. We keep
positive and negative sums separately so subtraction in ℕ occurs
only at the end. The lower sum adds each even term one round later,
so the degree-24 term contributes only to the upper bound. -/

@[expose] public section
namespace Sharp.FO.Large
namespace ExpMinus

def ceilDiv (a b : ℕ) := (a+b-1)/b

def square (s eLo eHi : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, l, u => Nat.ble eLo l && Nat.ble u eHi
  | n+1, l, u => square s eLo eHi n (l*l/s) (ceilDiv (u*u) s)

def pairs (num den eLo eHi : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, lp, lm, up, um =>
    Nat.ble 1 (lp-lm) && Nat.ble (lp-lm) (up-um) &&
      square scale eLo eHi 7 (lp-lm) (up-um)
  | n+1, m, lo, hi, lp, lm, up, um =>
    let j := 2*m+1
    let d := den*j
    let d' := d+den
    let ol := lo*num/d
    let oh := ceilDiv (hi*num) d
    let el := ol*num/d'
    let eh := ceilDiv (oh*num) d'
    pairs num den eLo eHi n (m+1) el eh (lp+lo) (lm+oh) (up+eh) (um+ol)

end ExpMinus

/-- Validate lower and upper bounds in units of 1/scale for exp(-dust/z). -/
def expCheck (dust z eLo eHi : ℕ) : Bool :=
  Nat.ble 1 z && Nat.ble dust (40*z) &&
  ExpMinus.pairs dust (128*z) eLo eHi 12 0 scale scale 0 0 scale 0

end Sharp.FO.Large
