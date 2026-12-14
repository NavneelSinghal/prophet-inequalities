module

public import ProphetSecretary.Companion

/-! Signed interval endpoints at a common precision for all three anchor
checks and the rate intervals. An inverted interval denotes failure. -/
@[expose] public section
open Real Set
namespace Sharp.IID.Middle

namespace Q
def scale : ℤ := 10^40
noncomputable def val (a : ℤ) := (a:ℝ)/(scale:ℝ)
theorem scale_pos : 0 < (scale:ℝ) := Int.cast_pos.mpr (by decide)
def ceil (a b : ℤ) := -((-a)/b)
end Q

structure Q where
  lo : ℤ
  hi : ℤ

namespace Q
def Holds (a : Q) (x : ℝ) : Prop := val a.lo ≤ x ∧ x ≤ val a.hi
def exact (a : ℤ) : Q := ⟨a,a⟩
def nat (a : ℕ) := exact (a * scale)
def add (a b : Q) : Q := ⟨a.lo+b.lo,a.hi+b.hi⟩
def neg (a : Q) : Q := ⟨-a.hi,-a.lo⟩
def sub (a b : Q) : Q := add a (neg b)
def mul (a b : Q) : Q :=
  let p := a.lo*b.lo
  let q := a.lo*b.hi
  let r := a.hi*b.lo
  let s := a.hi*b.hi
  ⟨min (min p q) (min r s) / scale,ceil (max (max p q) (max r s)) scale⟩
def div (a b : Q) : Q :=
  ⟨min (a.lo*scale/b.lo) (a.lo*scale/b.hi),
    max (ceil (a.hi*scale) b.lo) (ceil (a.hi*scale) b.hi)⟩
def byNat (a : Q) (j : ℕ) : Q := ⟨a.lo/j,ceil a.hi j⟩
def positive (a : Q) : Bool := decide (0 < a.lo)
def subset (a b : Q) : Bool := decide (b.lo ≤ a.lo) && decide (a.hi ≤ b.hi)
end Q

end Sharp.IID.Middle
