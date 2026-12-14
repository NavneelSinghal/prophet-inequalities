module

public import ProphetSecretary.Proofs.IID.UpperProphet
public import ProphetSecretary.Proofs.IID.Prophet

/-! The stream is parameterized by decreasing rank. A polynomial piece
with endpoints l,r is traversed from z=1 to z=0. -/
@[expose] public section
noncomputable section
namespace Sharp.IID.Upper

def axis (l : ℕ) := mass l size

def onPiece (l r : ℕ) (f : Coeffs) (z : ℝ) :=
  piece f ((axis l-z) / mass l r)

def reward (z : ℝ) : ℝ :=
  if z ≤ axis e₂ then onPiece e₂ size q2 z
  else if z ≤ axis e₁ then onPiece e₁ e₂ q1 z
  else onPiece 0 e₁ q0 z

theorem axis_zero : axis 0 = lam := by
  norm_num [axis,mass,len,lam,rate,size,base,B]

theorem axis_end : axis size = 0 := by simp [axis,mass,len]

theorem length {l r : ℕ} (h : l ≤ r) (hr : r ≤ size) :
    axis l - axis r = mass l r := by
  unfold axis mass len
  push_cast [Nat.cast_sub hr,Nat.cast_sub (h.trans hr),Nat.cast_sub h]
  ring

theorem order : 0 < axis e₂ ∧ axis e₂ < axis e₁ ∧ axis e₁ < lam := by
  norm_num [axis,mass,len,e₁,e₂,lam,rate,size,base,B]

end Sharp.IID.Upper
