module

public import ProphetSecretary.Proofs.IID.Barrier
public import ProphetSecretary.Proofs.IID.UpperIntegrals
public import ProphetSecretary.Proofs.IID.UpperStep

/-! Each cutoff selects either endpoint or a polynomial in local time.
The tests for the interior case bound the distance to the true reward,
so the cutoff need not be an exact inverse. -/
@[expose] public section
namespace Sharp.IID.Upper.Barrier

inductive Cut where
  | start | stop | middle (z : Coeffs)

def oneP : Coeffs := [(D:ℤ)]
def sure : ℤ := ((anchor*size*M*10^31:ℕ):ℤ)

def Cut.ok : Cut → Bool
  | .start | .stop => true
  | .middle z => decide (top z ≤ (D:ℤ)) && decide (top (scale (-1) z) ≤ 0)

def bound (f T Y : Coeffs) : Cut → Coeffs
  | .start =>
    let e := max 0 (top (plus Y (prod T [-(evalZ (mark f) 0)])))
    plus (subP (prod T [evalZ (area f) 1]) Y) [e]
  | .stop =>
    [max 0 (top (subP (prod T [evalZ (mark f) 1]) Y))]
  | .middle z =>
    let up := composeUp z (mark f)
    let dn := composeDown z (mark f)
    let g := composeDown z (area f)
    let e := max 0 (max (top (subP (prod T up) Y))
                        (top (plus Y (prod T (scale (-1) dn)))))
    plus (plus (prod T (subP [evalZ (area f) 1] g)) (prod Y (subP z oneP))) [e]

structure Cuts where
  first : Cut
  second : Cut
  third : Cut

def Cuts.ok (c : Cuts) := c.first.ok && c.second.ok && c.third.ok

def gain (T Y : Coeffs) (c : Cuts) :=
  plus (plus (prod [lenZ 0 e₁] (bound q0 T Y c.first))
             (prod [lenZ e₁ e₂] (bound q1 T Y c.second)))
       (prod [lenZ e₂ size] (bound q2 T Y c.third))

structure Step where
  a : ℤ
  h : ℤ
  V : Coeffs
  W : Coeffs
  X : Cuts
  Y : Cuts

namespace Step
variable (p : Step)
def time : Coeffs := [p.a,p.h]
def bumpV : ℤ :=
  max 0 (top (subP (prod [p.h] (plus oneP (gain oneP p.V p.X))) (derivative p.V)))
def v := plus p.V [0,p.bumpV]
def errW (m : Coeffs) :=
  top (subP (prod [p.h] (plus (plus p.time (gain p.time p.W p.Y)) m)) (derivative p.W))
def bumpW := max 0 (max (p.errW [sure]) (p.errW p.v))
def w := plus p.W [0,p.bumpW]
def ok := decide (0 ≤ p.a) && decide (0 ≤ p.h) && decide (p.a+p.h ≤ (D:ℤ)) && p.X.ok && p.Y.ok
end Step

end Sharp.IID.Upper.Barrier
