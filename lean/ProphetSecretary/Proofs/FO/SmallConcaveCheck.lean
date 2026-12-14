module

public import ProphetSecretary.Proofs.FO.SmallConcave
public import ProphetSecretary.Proofs.FO.SmallFastDefs

/-! Discrete second differences of the two numerator sequences.
This checks the shape used to locate their maxima on subintervals. -/
@[expose] public section
namespace Sharp.FO.Small.Seq

def fastF (j : ℕ) : ℤ := ((j:ℤ)+1)*fastRowR j-100*(N:ℤ)*fastExpLo (j+1)
def fastF₂ (j : ℕ) : ℤ := (j:ℤ)*fastRowR j-100*(N:ℤ)*fastExpLo j

def test (f : ℕ → ℤ) (b j : ℕ) :=
  if j < b then decide (f j + f (j+2) ≤ 2*f (j+1))
  else decide (2*f (j+1) ≤ f j + f (j+2))

def check (j : ℕ) :=
  (if j+2 < last then test fastF 3092 j && test fastF₂ 3097 j else true) &&
  (if 275 ≤ j ∧ j+1 < last then decide (fastRowR (j+1) ≤ fastRowR j) else true)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checks : verify check 12 0 := by
  apply verify_more <;> apply verify_more <;> apply verify_more <;> decide +kernel

lemma seconds {j : ℕ} (hj : j+2 < last) :
    test fastF 3092 j ∧ test fastF₂ 3097 j := by
  have hh := (Bool.and_eq_true _ _).mp (verify_rows checks j (by omega))
  simpa [hj] using hh.1

lemma decreasing {j : ℕ} (hj : 275 ≤ j) (hj' : j+1 < last) :
    fastRowR (j+1) ≤ fastRowR j := by
  have hh := (Bool.and_eq_true _ _).mp (verify_rows checks j (by omega))
  simpa [hj,hj'] using hh.2

end Sharp.FO.Small.Seq
