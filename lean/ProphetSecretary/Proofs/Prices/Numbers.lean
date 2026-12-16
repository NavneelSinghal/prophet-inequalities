module

public import ProphetSecretary.Proofs.Prices.Domain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
open Real Set
namespace Sharp.Prices.Cert

/-! The exclusion tests of lean/inputs/secretary/prices/exclude.cpp. The comparisons use
natural numbers. To avoid truncating signed intermediate results,
subtracted terms in the final tests are moved to the opposite side.
The sign of a clipped difference in an upper bound is harmless. -/

structure State where
  r : ℕ
  area : ℕ
  M : ℕ
  V : ℕ
  K : ℕ

namespace Box
variable (b : Box)

def Vcap := min Vmax (hi (up c (S+b.W)) (2*(S-c)))
abbrev forbidden (v : ℕ) :=
  up b.D (S-v) + up (max b.D (S/2)) (m2 v) < dn c₀ b.q
def bisect : ℕ → ℕ → ℕ → ℕ
  | 0, _, y => y
  | n+1, x, y =>
    let m := (x+y)/2
    if b.forbidden m then bisect n x m else bisect n m y

def delta := min (min b.d (S/2)) (b.bisect 16 0 (min b.d (S/2)))
def Kcap :=
  let k := up b.Vcap b.L
  if b.D ≤ S ∧ b.forbidden b.delta then
    min k (b.delta+ce (up b.L (b.D+b.delta)) 2)
  else k
def Mcap := min (up b.W b.Vcap) (b.Kcap-dn (b.ell-b.w) b.a)
def start : State := ⟨0,0,b.Mcap,b.Vcap,b.Kcap⟩

def z (s : State) := b.W-s.r
def lb (s : State) := min b.L (logUpper (b.z s))
def Vnext (s : State) :=
  min s.V (hi (up c (S+up b.q b.Mu+up s.r b.B)-dn (S-b.F) s.area)
    (S-up c (b.z s)))
def Mnext (s : State) :=
  min s.M (up (b.z s) (b.Vnext s)+up s.r b.B-lo s.area c)
def Knext (s : State) :=
  let V := b.Vnext s
  let L := b.lb s
  min s.K (min (hi (b.Mnext s) b.tau)
    (up L V + up (b.L-L) (min b.B V) - lo s.area c))
def move (s : State) : State :=
  ⟨s.r,s.area,b.Mnext s,b.Vnext s,b.Knext s⟩

def sig (x M : ℕ) := lo (2*(x-M)) (S+b.Q)
abbrev badRange (s : State) : Prop :=
  b.low > s.V ∨ b.mu+S/2 > s.V ∨ s.V < Vmin ∨ s.M < dn b.w b.a ∨
    b.sig b.a s.M + (b.low-max b.a s.M) > S ∨ b.sig b.d s.M > c ∨ s.K < dn b.ell b.a
def jump₁ (x t : ℕ) (s : State) :=
  let rem := s.K-dn b.ell b.a
  let err := ce (up (m2 b.L) (ce (s.V-b.a) 4 - t)) 2
  up b.L (b.A-x/2-t) + rem + min (ce (up b.L rem) 2) err
def jump₂ (t : ℕ) (s : State) :=
  let rem := s.K-dn b.ell b.a
  hi (up b.L (ce b.A 2-dn t b.den)+rem) b.den

def gain (t : ℕ) :=
  let y := dn t b.ell
  let v := y+p2 y/2+p3 y/6
  lo v (S+v)
def mult (t r : ℕ) :=
  let e := dn b.tau t
  if e > r then p2 (S-hi r e) else 0
def density₁ (x t : ℕ) (s : State) :=
  dn (dn b.q (S-b.jump₁ x t s)) (S+b.gain t/2)
def density₂ (t r : ℕ) (s : State) :=
  dn (dn b.q (S-b.jump₂ t s)) (S+dn (b.mult t r) (b.gain t)/2)

def mass₀ (s : State) :=
  let p := dn (dn (S-c) (p2 b.a)) (S-ce b.a 3)
  let chord := 2*S + up 44000000 (s.V-S)
  lo p (up (up chord c) b.G)
def mass₁ (s : State) :=
  let k := b.density₁ b.d (b.sig b.d s.M) s
  let z := dn b.g (root (dn b.tau k))
  if b.g > 0 then S-hi (up b.F b.gap) (b.g+z) else 0
def ratio (s : State) :=
  lo (dn b.q b.a + dn (S-b.q) (b.sig b.a s.M)/6) (S+b.q)
abbrev contact (s : State) : Prop :=
  let p := max (b.mass₀ s) (b.mass₁ s)
  let x := up (S-b.t) b.G - dn b.t b.h
  let R := b.ratio s
  b.mass₀ s > S-b.t ∨
    (R > b.G ∧ dn b.q (dn (dn c₀ p) (R-b.G)) > 2*up R (m2 x))
abbrev moment (s : State) : Prop :=
  let x := b.q+s.r
  let y := root (S+lo (dn c₀ (p2 x)) (S-c₀))
  let Y := root (S+hi (up c₀ (m2 x)) (S-c₀))+1
  let l := lo (dn c₀ x) (up (S-c₀) Y)
  let d := lo (dn (S-b.F) s.area) c
  up b.q b.Mu+up s.r b.B + up (b.B-l) (S-x) + S < y+d

def weight := min (S/2) (2*m2 b.smax)
def pre (s : State) :=
  min (S-b.tau) (up b.weight b.L + up (S/2-b.weight) (b.lb s))
def Hloss (s : State) :=
  let e := s.V-b.low
  let u := S/2-e
  let high := m2 u - 2*p3 u/3
  max (hi S (6*(S-b.z s))) (up c e+hi high (S-b.z s))
def Lloss := ce (4*m3 b.smax) 3
abbrev quadratic (s : State) : Prop :=
  let r := S-b.pre s-c
  let β := lo (lo s.area c) b.gap
  let G₀ := up b.Lloss (b.L-β)
  let G₁ := b.Hloss s-b.Lloss-dn b.tau (dn r c)
  let G₂ := b.Lloss+dn b.tau (p2 c)
  let y := min (b.z s) (hi G₁ G₂)
  let x := min (b.z s) (lo G₁ G₂)
  G₂ > 0 ∧ S/2+dn (S-c) b.low+dn b.tau (p2 r)/2+dn G₂ (p2 x)/2 >
    c+G₀+up G₁ y

def cell (s : State) (n i : ℕ) :=
  let x := b.d+b.g*i/n
  let y := b.a+b.h*i/n
  let u := b.density₁ x (b.sig x s.M) s
  let v := b.density₂ (b.sig b.a s.M+(y-max s.M b.a)) (ce ((i+1)*b.H) n) s
  let p := dn b.g u
  let q := dn b.h v
  let j := 2*n-2*i-1
  (p+q, dn p (b.h+b.g*j/(2*n))+dn q (b.h*j/(2*n)))
def totals (s : State) (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | i+1 =>
    let t := totals s n i
    let x := b.cell s n i
    (t.1+x.1,t.2+x.2)
def integrate (s : State) (n : ℕ) : State :=
  let t := b.totals s n n
  let m := t.1/n
  let I := max s.area (max (t.2/n) (dn b.tau (p2 m)/2))
  let r := max s.r (lo (max m (lo I b.H)) c)
  ⟨r,I,s.M,s.V,s.K⟩

abbrev impossible (s : State) : Prop :=
  s.r > b.W ∨ s.area > up (up c b.W) b.H

end Box
end Sharp.Prices.Cert
