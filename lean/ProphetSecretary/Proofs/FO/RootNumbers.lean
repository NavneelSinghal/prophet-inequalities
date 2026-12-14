module

public import ProphetSecretary.FreeOrder

/-!
Integer arithmetic in free-order/supplement/root.py, lines 12–58. All nodes
are multiples of 1 / S. Each side is summed over cells, so an interior
trapezoid node contributes twice.
-/
@[expose] public section

namespace Sharp.FO.Quad

def S : ℕ := 10^26
def N : ℕ := 2^16
def K : ℕ := 10^8

def terms (x : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, k, v => v / k + terms x n (k+1) (v*x/S)

def loss (x : ℕ) := terms x 96 1 x

def level : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, u => if 2*u < S then level n (2*u)+1 else 0

def logLow (u : ℕ) :=
  let k := level 17 u
  k * loss (S/2) + loss (S-u*2^k)

def logHigh (u : ℕ) := logLow u + 289*(level 17 u+1)

def divisor (g u z : ℕ) := (K-g)*S*S + g*u*(S+z)
def upper (u : ℕ) :=
  let d := divisor 74544032 u (logLow u)
  (74544032 * S^3 + d - 1) / d
def lower (u : ℕ) := 74544034 * S^3 / divisor 74544034 u (logHigh u)
def node (i : ℕ) := i * (S/(2*N))
def trap (i : ℕ) := upper (node (2*i)) + upper (node (2*(i+1)))
def mid (i : ℕ) := lower (node (2*i+1))

def block (v : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, i => v i
  | k+1, i => block v k i + block v k (i+2^k)

end Sharp.FO.Quad
