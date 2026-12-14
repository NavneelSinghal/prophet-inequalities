module

public import ProphetSecretary.Proofs.FO.SmallCheckRows
public import ProphetSecretary.Proofs.FO.SmallCheckStops
public import ProphetSecretary.Proofs.FO.SmallEnvelopeData

/-! Verification predicates for small.py's prefix losses. Left of the
diagonal, multiplying a cell by its column denominator separates row and
column variables. The tangent at j controls all earlier columns starting
at startRow j. Three cumulative sums then suffice to bound the loss. -/
@[expose] public section
open Real Set
namespace Sharp.FO.Small


def endRow (b : ℕ) : ℕ → ℕ :=
  if b = 11 then row11 else
  if b = 14 then row14 else
  if b = 16 then row16 else
  if b = 17 then row17 else
  if b = 18 then row18 else
  if b = 19 then row19 else
  if b = 20 then row20 else
  if b = 21 then row21 else
  if b = 22 then row22 else
  if b = 23 then row23 else
  if b = 24 then row24 else
  if b = 25 then row25 else
  if b = 26 then row26 else
  if b = 27 then row27 else
  if b = 29 then row29 else
  if b = 31 then row31 else
  if b = 35 then row35 else
  if b = 42 then row42 else
  if b = 57 then row57 else
  if b = 101 then row101 else
  if b = 254 then row254 else
  fun _ => 0

def startsOK (j : ℕ) :=
  let l := startRow j
  let h := j+1
  Nat.ble h l && Nat.ble l last &&
    Nat.ble (100*(l+N)*fastExpHi l + h*j*fastRowR (j-1) + j*100*N*fastExpLo h)
      (j*h*fastRowR j + h*100*N*fastExpLo j)

def lossCheck (b j : ℕ) :=
  let h := j+1
  let l := startRow j
  let r := endRow b j
  let c := h*(fastRowR j+100)
  let d := 100*N*fastExpLo h
  let bonus := if j < 275 then fastMassLo j*(top j-fastRowR j) else 0
  Nat.ble l r && Nat.ble r last && Nat.ble (fastTHi r) (Env.v b j) &&
    Nat.ble (1 + h*eps (b+1)*S + sumY r + c*sumZ r + h*sumX l + d*sumZ l)
      (h*(bonus + sumX r) + d*sumZ r + sumY l + c*sumZ l)

def query (b j : ℕ) :=
  Nat.ble S (Env.v b j) || (Nat.ble j 1535 && lossCheck b j)

def queries (b : ℕ) := verify (query b) 12 1

set_option maxHeartbeats 1500000 in
theorem startsA : verify startsOK 10 1 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem startsB : verify startsOK 9 1024 = true := by decide +kernel

theorem starts_ok {j : ℕ} (hj : 0 < j) (hu : j ≤ 1535) : startsOK j = true := by
  by_cases h : j < 1024
  · exact verify_spec startsA j ⟨hj,by norm_num; omega⟩
  · exact verify_spec startsB j ⟨by omega,by norm_num; omega⟩

end Sharp.FO.Small
