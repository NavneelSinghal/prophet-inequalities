module

public import ProphetSecretary.Proofs.FO.LargeBlock
public import ProphetSecretary.Proofs.FO.LargeGridCode
public import ProphetSecretary.Proofs.FO.DistinguishedCode

@[expose] public section
namespace Sharp.FO.Large

/-- All checks on one rectangle except the pairwise block recurrence.
The zero node uses the initialized threshold in large.py, line 155.
Only positive coordinates need the rational threshold formula. -/
def otherCheck (r : Rect) (B c : ℕ) (p : Params) (m : ℕ) (N : ℕ → Node)
    (f : ℕ → Face) : Bool :=
  gridCheck r B c p m N f &&
  constCheck N m r.d₀ r.v₀ B c &&
  GridCheck.every (fun i =>
    Nat.beq (N i).hb (loss (N i).b) &&
    (Nat.beq (N i).x 0 || Nat.beq (N i).b (cutNat c (N i).x (N i).P))) (m+1) &&
  GridCheck.every (fun i => Nat.ble ((scale-(N i).C)*cap B c (N m).x) (N i).D) m

end Sharp.FO.Large
