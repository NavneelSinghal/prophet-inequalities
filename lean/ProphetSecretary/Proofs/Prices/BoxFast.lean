module

public import ProphetSecretary.Proofs.Prices.Numbers

/-! Exact square roots for the moment and contact comparisons. The
five Newton steps only propose a candidate. The two square comparisons
certify its value, with the original root as an unconditional fallback. -/
@[expose] public section
namespace Sharp.Prices.Cert

def newton (n y : ℕ) := Nat.div (Nat.add y (Nat.div n y)) 2
def quickRoot (x : ℕ) : ℕ :=
  let n := Nat.mul S x
  let a := Nat.shiftLeft 1 (Nat.div (Nat.add n.log2 2) 2)
  let b := newton n a
  let c := newton n b
  let d := newton n c
  let e := newton n d
  let y := newton n e
  let z := Nat.add y 1
  bif (Nat.ble (Nat.mul y y) n && Nat.blt n (Nat.mul z z)) then y else root x
theorem quickRoot_eq (x : ℕ) : quickRoot x = root x := by
  unfold quickRoot
  dsimp only
  cases h : (Nat.ble _ _ && Nat.blt _ _)
  · rfl
  · apply Nat.eq_sqrt.mpr
    simp only [Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at h
    exact h

namespace Box
variable (b : Box) (s : State)

def quickMass₁ :=
  let k := b.density₁ b.d (b.sig b.d s.M) s
  let z := dn b.g (quickRoot (dn b.tau k))
  if b.g > 0 then S-hi (up b.F b.gap) (b.g+z) else 0

def quickContact : Bool :=
  let p := max (b.mass₀ s) (b.quickMass₁ s)
  let x := up (S-b.t) b.G - dn b.t b.h
  let R := b.ratio s
  decide (b.mass₀ s > S-b.t ∨
    (R > b.G ∧ dn b.q (dn (dn c₀ p) (R-b.G)) > 2*up R (m2 x)))

def quickMoment : Bool :=
  let x := b.q+s.r
  let y := quickRoot (S+lo (dn c₀ (p2 x)) (S-c₀))
  let Y := quickRoot (S+hi (up c₀ (m2 x)) (S-c₀))+1
  let l := lo (dn c₀ x) (up (S-c₀) Y)
  let d := lo (dn (S-b.F) s.area) c
  decide (up b.q b.Mu+up s.r b.B + up (b.B-l) (S-x) + S < y+d)

variable {b s}

theorem quickMoment_sound : b.quickMoment s = true → b.moment s := by
  simp only [quickMoment,quickRoot_eq,decide_eq_true_eq,moment,imp_self]

theorem quickContact_sound : b.quickContact s = true → b.contact s := by
  simp only [quickContact,quickMass₁,quickRoot_eq,decide_eq_true_eq,contact,mass₁,imp_self]

end Box
end Sharp.Prices.Cert
