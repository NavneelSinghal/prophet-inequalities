module

public import ProphetSecretary.Proofs.Prices.Chords

/-! The subdivision is only used to select admissible pieces. Every proposed
cut is clipped to the remaining interval. Intervals that straddle the kink
in the lower clock bound can be discarded. -/
@[expose] public section
namespace Sharp.Prices.Cert
open Set

def addPair (p q : ℕ × ℕ) := (p.1+q.1,p.2+q.2)

namespace Box
variable (b : Box)

def segment (s : State) (right : Bool) (x y : ℕ) :=
  if y ≤ s.M ∨ s.M ≤ x then b.piece s right x y else (0,0)

def sumFrom (s : State) (right : Bool) : List ℕ → ℕ → ℕ × ℕ
  | [], x => b.segment s right x (b.stopX right)
  | y::ys, x =>
    let z := max x (min y (b.stopX right))
    addPair (b.segment s right x z) (sumFrom s right ys z)

def cuts (s : State) (right : Bool) : List ℕ :=
  let m := min (b.stopX right) (max s.M (b.startX right))
  let p := (m+b.stopX right)/2
  if right then
    let k := max s.M b.a + lo (ce b.A 2 - dn b.den (b.sig b.a s.M)) b.den
    [m, min p k, max p k]
  else
    let k := 2*(b.A*(S+b.Q)+2*S*s.M)/(5*S+b.Q)
    let e := s.M + dn (ce (s.V-b.a) 4) (S+b.Q)/2
    [m, min p (min e k), max (min e k) (min p (max e k)), max p (max e k)]

def subtotal (s : State) (right : Bool) :=
  b.sumFrom s right (b.cuts s right) (b.startX right)

def sumPieces (s : State) := addPair (b.subtotal s false) (b.subtotal s true)

def advance (s : State) : State :=
  let a := b.sumPieces s
  let I := max s.area (max a.2 (dn b.tau (p2 a.1)/2))
  let r := max s.r (lo (max a.1 (lo I b.H)) c)
  ⟨r,I,s.M,s.V,s.K⟩

end Box
end Sharp.Prices.Cert
