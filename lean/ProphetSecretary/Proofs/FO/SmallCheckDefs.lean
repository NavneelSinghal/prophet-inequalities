module

public import ProphetSecretary.FreeOrder

/-! Integer representations used in free-order/supplement/small.py.
The offset makes the signed cell heights natural numbers. -/
@[expose] public section
open Real Set

namespace Sharp.FO.Small

def N : ℕ := 256
def S : ℕ := 10^20
def last : ℕ := 4096
def offset : ℕ := 30000*S

def ceilDiv (a b : ℕ) := (a+b-1)/b

def denom (k : ℕ) := k.factorial * N^k

/-- Numerators of positive and negative terms of the Taylor polynomial
with common denominator k! N^k. -/
def terms (i parity : ℕ) : ℕ → ℕ
  | 0 => if parity = 0 then 1 else 0
  | k+1 => terms i parity k * ((k+1)*N) + if (k+1)%2 = parity then i^(k+1) else 0

def expLo (i : ℕ) := S * (terms i 0 79 - terms i 1 79) / denom 79
def expHi (i : ℕ) := ceilDiv (S * (terms i 0 80 - terms i 1 80)) (denom 80)

def rowR (j : ℕ) :=
  let m := 10*N
  let h := if j < N then j+1 else j
  let v := min (j+1) m
  ceilDiv (h*expHi h*(3*m^2+2*v*m+v^2)) (N*6*m^2)

def gapAt (k h : ℕ) :=
  if h < k+N then (N * expLo h - (k+N-h)*expHi k)/h
  else (N * expLo h + (h-(k+N))*expLo k)/h

def gapD (i j : ℕ) :=
  if j < i then gapAt i (j+1) else if i < j then gapAt (i+1) j else 0

def entry (i j : ℕ) :=
  if i < last then
    if j < last then rowR j + offset - 100*gapD i j
    else offset + 16 * expHi last
  else offset + S

noncomputable def grid : Grid where
  m := last
  x i := (i:ℝ)/N
  start := by simp
  inc := by
    intro i _ j _ hij
    exact div_lt_div_of_pos_right (by exact_mod_cast hij) (by norm_num [N])

noncomputable def cells (i j : ℕ) := ((entry i j:ℝ) - offset) / S

def gLo : ℕ := 74544032 * 10^12
def gHi : ℕ := 74544034 * 10^12

def tLo (i : ℕ) := S - ceilDiv ((N+i) * expHi i) N
def tHi (i : ℕ) := S - ((N+i) * expLo i) / N
def pLo (g t : ℕ) := g*S^2 / (S^2 - g*t)
def pHi (g t : ℕ) := ceilDiv (g*S^2) (S^2 - g*t)
def massLo (i : ℕ) := pLo gLo (tLo (i+1)) - pHi gLo (tHi i)
def massHi (i : ℕ) :=
  pHi gHi (if i < last then tHi (i+1) else S) - pLo gHi (tLo i)

def nodeInt (k : ℕ) := (S / N^2) * k^2
def eps (k : ℕ) := (4*S / (5*N^2)) * k^2

end Sharp.FO.Small
