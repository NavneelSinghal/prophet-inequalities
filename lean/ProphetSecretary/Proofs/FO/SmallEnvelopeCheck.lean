module

public import ProphetSecretary.Proofs.FO.SmallEnvelopeDefs

/-! Integer checks for the last two functions of free-order/supplement/small.py.
A candidate stores the maximizing column indices. At node i we need to
compare against columns between the two neighboring maximizing indices.
The proof that these comparisons suffice uses the increasing line slopes. -/

@[expose] public section
namespace Sharp.FO.Small.Env

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => every f n && f n

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

def column (data j : ℕ) :=
  if j = 1 then max (read data j) (S/N) else read data j

def better (data i j b : ℕ) :=
  decide (column data j * b + nodeInt i * j ≤ column data b * j + nodeInt i * b)

def left (best i : ℕ) := if i = 0 then 1 else index best (i-1)
def right (best lastCol i : ℕ) := if i = N then lastCol else index best (i+1)

def bestAt (data best lastCol i : ℕ) :=
  let b := index best i
  let l := left best i
  let r := right best lastCol i
  decide (1 ≤ b ∧ b ≤ lastCol ∧ l ≤ b ∧ b ≤ r) &&
    every (fun k => better data i (l+k) b) (r-l+1)

def weight (data best i : ℕ) :=
  let b := index best i
  min (S-nodeInt i) (ceilDiv (N*(column data b-nodeInt i)) b)

def area (data best i : ℕ) :=
  (nodeInt (i+1)-nodeInt i) * (weight data best i + weight data best (i+1))

def weighted (data best i : ℕ) :=
  ceilDiv (100*S*area data best i) (200*S^2 - 29*gHi*nodeInt (i+1))

/-- The constants are 10^20 times the integral bound, and
(2·10^9)^2 times 1, (a·c)^2, and c·(1-a), respectively. -/
def integral : ℕ := 21548271207093034812
def L : ℕ := 4000000000000000000
def P : ℕ := 4673279737199244196
def C : ℕ := 1476446028000000000
def target : ℕ := integral + 56*10^15

def numerical (a data best : ℕ) :=
  decide (L*target*2*S + P*total (area data best) N ≤ (L*eps a + C*S)*2*S ∧
    171*L*target + 200*P*total (weighted data best) N ≤ 171*L*eps a + 200*C*S)

def check (a data best lastCol : ℕ) :=
  decide (1 ≤ lastCol ∧ lastCol ≤ last ∧ column data lastCol = S) &&
    every (bestAt data best lastCol) (N+1) && numerical a data best

end Sharp.FO.Small.Env
