module

public import ProphetSecretary.Proofs.FO.LargeDP

/-! Compact transport for the untrusted integer proposals. Neither the
choice of field widths nor the encoder is needed in the soundness proof. -/
@[expose] public section
namespace Sharp.FO.Large

def unpack (c z : ℕ) : Node :=
  let x := z &&& (2^98-1)
  let C := (z >>> 98) &&& (2^87-1)
  let P := (z >>> 185) &&& (2^185-1)
  let D := (z >>> 370) &&& (2^365-1)
  let y := z >>> 735
  let den := Nat.mul c x
  let b := if x = 0 then 0 else
    min A (Nat.sub scale (Nat.div (Nat.add (Nat.mul P scale) (Nat.sub den 1)) den))
  ⟨x,C,P,b,lossNat b,D,y⟩

end Sharp.FO.Large
