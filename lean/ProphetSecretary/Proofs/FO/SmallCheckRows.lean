module

public import ProphetSecretary.Proofs.FO.SmallFastDefs
public import ProphetSecretary.Proofs.FO.SmallCheckData
public import ProphetSecretary.Proofs.FO.SmallCheckTotals

/-! Check each proposed maximizing cell by direct evaluation.
The cumulative sums store the full integral and the three coefficients
needed to evaluate all active prefix loss bounds. -/
@[expose] public section
open Real Set
namespace Sharp.FO.Small


def winnerCheck (i : ℕ) :=
  let j := winner i
  let d := if j < i then (N * fastExpLo (j+1) - (i+N-(j+1))*fastExpHi i)/(j+1) else 0
  Nat.ble (j+1) last && Nat.ble j (i+1) &&
    Nat.beq (fastRowR j + offset - 100*d) (top i + offset)

def sumsCheck (i : ℕ) :=
  let e := fastExpHi i
  let q := fastMassLo i
  Nat.beq (sumX (i+1)) (sumX i + q*(top i+100*e)) &&
  Nat.beq (sumY (i+1)) (sumY i + q*100*(i+N)*e) &&
  Nat.beq (sumZ (i+1)) (sumZ i + q) &&
  Nat.beq (sumA (i+1)) (sumA i + top i * fastMassHi i) &&
  Nat.ble ((i+1+N)*fastExpHi (i+1)) ((i+N)*e) &&
  (Nat.ble 275 i || Nat.ble (fastRowR i) (fastRowR (i+1)))

def rowCheck (i : ℕ) := winnerCheck i && sumsCheck i

set_option maxHeartbeats 1500000 in
theorem rows0 : verify rowCheck 9 0 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem rows1 : verify rowCheck 9 512 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem rows2 : verify rowCheck 9 1024 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem rows3 : verify rowCheck 9 1536 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem rows4 : verify rowCheck 9 2048 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem rows5 : verify rowCheck 9 2560 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem rows6 : verify rowCheck 9 3072 = true := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem rows7 : verify rowCheck 9 3584 = true := by decide +kernel

theorem rows_ok : verify rowCheck 12 0 = true := by
  apply verify_more
  · apply verify_more
    · exact verify_more rows0 rows1
    · exact verify_more rows2 rows3
  · apply verify_more
    · exact verify_more rows4 rows5
    · exact verify_more rows6 rows7

theorem winner_mem {i : ℕ} (hi : i < last) : winner i ≤ last := by
  have h := verify_rows rows_ok _ hi
  simp only [rowCheck, winnerCheck, Bool.and_eq_true, Nat.ble_eq] at h
  exact Nat.le_of_succ_le h.1.1.1

theorem sumA_last :
    sumA (last+1) = sumA last + top last * fastMassHi last := by decide +kernel

theorem aggregate_check : sumA (last+1) ≤ 21548271207093034812 * S := by decide +kernel

end Sharp.FO.Small
