module

public import ProphetSecretary.Proofs.IID.BarrierData

@[expose] public section
namespace Sharp.IID.Upper.Barrier

structure Point where
  a : ℤ
  v : ℤ
  w : ℤ

def Step.test (p : Step) (l r : Point) : Bool :=
  p.ok && (p.a == l.a) && (p.a+p.h == r.a) &&
    decide (l.v ≤ evalZ p.V 0) && decide (l.w ≤ evalZ p.W 0) &&
    decide (evalZ p.v 1 ≤ r.v) && decide (evalZ p.w 1 ≤ r.w)

def Check : Point → Point → List (Step × Point) → Bool
  | l,r,[] => (l.a == r.a) && (l.v == r.v) && (l.w == r.w)
  | l,r,(p,b)::tail => p.test l b && Check b r tail

end Sharp.IID.Upper.Barrier
