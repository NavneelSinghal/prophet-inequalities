module

public import ProphetSecretary.Proofs.Windows.StripMomentCheck

/-! Compact lookup for generated moment receipts. A balanced selector
chooses a short packed literal before shifting and masking a single row. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.PackedMoment.Receipt
open Strip

def branch (k : ℕ) (lo hi : ℕ → ℕ) (i : ℕ) : ℕ :=
  bif Nat.ble k i then hi i else lo i

def lookup (bits stride : ℕ) (chunks : ℕ → ℕ) (i : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (chunks (Nat.div i stride))
    (Nat.mul bits (Nat.mod i stride))) (Nat.sub (Nat.shiftLeft 1 bits) 1)

/-- The input rows in one profile agree on the left ordinates and the weight.
Their charges and blocked omega columns play no part in the moment checks. -/
theorem reuse {s : Receipt} {p q : Input} {n : ℕ}
    (he : q = {p with omega := q.omega, charge := q.charge})
    (h : Span (s.check p) 0 n) : Span (s.check q) 0 n := by
  rw [he]
  exact h

end Sharp.Windows.StripDP.PackedMoment.Receipt
