module

public import ProphetSecretary.Proofs.Prices.BoxContact

/-! Piecewise lower bounds on the price density. Each segment uses a
single branch of the jump bound so that the upper bound is convex.
The two affine factors are integrated separately from the remaining
nonnegative part of the density. -/
@[expose] public section
open Real Set
namespace Sharp.Prices.Cert

def line (x y t : ℝ) : ℝ := (1-t)*x + t*y

def moments (w z P Q U V : ℕ) : ℕ × ℕ :=
  let c₀ := dn P U
  let c₁ := dn P V + dn Q U
  let c₂ := dn Q V
  let m := dn w ((2*c₀+c₁+2*c₂)/6)
  let i := (3*c₀+c₁+c₂)/12
  (m, dn z m + dn w (dn w i))

namespace Box
variable (b : Box)

def clock (s : State) (right : Bool) (x : ℕ) : ℕ :=
  if right then b.sig b.a s.M + (x-max s.M b.a) else b.sig x s.M

def boundJ (s : State) (right : Bool) (x : ℕ) : ℕ :=
  let v := b.clock s right x
  if right then b.jump₂ v s
  else up b.L (b.A-x/2-v) + (s.K-dn b.ell b.a) +
    ce (up (m2 b.L) (ce (s.V-b.a) 4 - v)) 2

def phi (s : State) (right : Bool) (y : ℕ) : ℕ :=
  if right then
    if 0 < b.sig b.a s.M then b.mult (b.clock s true y) (y-b.a) else 0
  else S

def credit (s : State) (right : Bool) (x : ℕ) := dn b.q (S-b.boundJ s right x)

def boost (s : State) (right : Bool) (y x : ℕ) :=
  S + dn (b.phi s right y) (b.gain (b.clock s right x)) / 2

def piece (s : State) (right : Bool) (x y : ℕ) : ℕ × ℕ :=
  if x < y ∧ b.boundJ s right x ≤ S ∧ b.boundJ s right y ≤ S then
    moments (y-x) (b.low-y) (b.credit s right x) (b.credit s right y)
      (b.boost s right y x) (b.boost s right y y)
  else (0,0)

def startX (right : Bool) : ℕ := if right then b.a else b.d
def stopX (right : Bool) : ℕ := if right then b.low else b.a

noncomputable def offset (u : Data) (right : Bool) : ℝ :=
  if right then u.a - val b.a else u.d - val b.d

end Box
end Sharp.Prices.Cert
