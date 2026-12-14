module

public import ProphetSecretary.Proofs.FO.LargeScale

/-! Integer data for the large-speed rectangle checks. The coordinates
and the threshold are in units of 1/scale. The integrated deficit P is
in units of 1/scale², and suffix bounds are in units of 1/scale⁴. -/
@[expose] public section

namespace Sharp.FO.Large

def A : ℕ := 74544034 * (scale / 10^8)
def one : ℕ := scale^4
def err : ℕ := one / 10^15

structure Node where
  x : ℕ
  C : ℕ
  P : ℕ
  b : ℕ
  hb : ℕ
  D : ℕ
  y : ℕ

/-- An interval height is encoded by the scaled argument of the logarithm
and a scaled lower bound for its value. -/
structure Level where
  u : ℕ
  H : ℕ

def input (l r : Node) : ℕ := A * (r.C-l.C) / (r.x-l.x)

def R (c : ℕ) (j : Node) (v : Level) : ℤ :=
  (j.P : ℤ) * ((v.H - j.hb : ℕ) : ℤ) - (j.x : ℤ) * c * ((v.u - j.b : ℕ) : ℤ)

def block (B c : ℕ) (l r : Node) (v : Level) : ℤ :=
  ((r.x-l.x : ℕ) : ℤ) * v.H * (scale:ℤ)^2 + (B:ℤ) * (R c r v - R c l v)

end Sharp.FO.Large
