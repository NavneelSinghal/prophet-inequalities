module

public import ProphetSecretary.Proofs.FO.SmallCheckData
public import ProphetSecretary.Proofs.FO.SmallFastDefs

/-! Local comparisons for the row maxima in small.py:aggregate.
For a row endpoint k, exponential enclosure e, and column endpoint
j+d, the signed difference is plus − minus. Cross addition allows
all numerical checks to use natural numbers. -/

@[expose] public section
namespace Sharp.FO.Small.Row

def plus (k e d j : ℕ) :=
  (j+d)*(fastRowR j+100) + 100*(k+N)*e

def minus (i e d j : ℕ) :=
  (j+d)*(top i+100*e) + 100*N*fastExpLo (j+d)

def nonpos (i k e d j : ℕ) := Nat.ble (plus k e d j) (minus i e d j)

def cmp (i k e d a b : ℕ) :=
  Nat.ble (plus k e d a + minus i e d b) (plus k e d b + minus i e d a)

def checkShort (i : ℕ) :=
  let e := fastExpHi i
  (Nat.ble i 0 || nonpos i i e 1 (i-1)) &&
  (Nat.ble i 1 || cmp i i e 1 (i-2) (i-1))

def checkLong (i : ℕ) :=
  let w := winner i
  let e := fastExpHi i
  Nat.ble w 3091 && Nat.ble (minus i e 1 w) (plus i e 1 w) &&
  nonpos i i e 1 (w-1) &&
  (Nat.ble i (w+1) || nonpos i i e 1 (w+1)) &&
  (Nat.ble i 3093 || nonpos i i e 1 (i-1))

def checkRight (i e : ℕ) :=
  nonpos i (i+1) e 0 (i+2) && cmp i (i+1) e 0 (i+3) (i+2) &&
  nonpos i (i+1) e 0 4095

def test (i : ℕ) :=
  Nat.ble (fastRowR i) (top i) &&
  Nat.ble (16*fastExpHi last) (top i) &&
  (bif Nat.ble i 275 then checkShort i else checkLong i) &&
  (Nat.ble 275 i || (Nat.beq (winner i) (i+1) && checkRight i (fastExpHi (i+1)) &&
    checkRight i (fastExpLo (i+1))))

end Sharp.FO.Small.Row
