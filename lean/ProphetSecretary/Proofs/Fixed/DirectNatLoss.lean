module

public import ProphetSecretary.Proofs.Fixed.DirectCertRows
public import ProphetSecretary.Proofs.Fixed.DirectCertTangent

/-! Packed loss comparisons. Store the two signed fields with a shift of one
scale unit. The shift in the offset contributes exactly the weight after the
outer floor. Each interval endpoint is checked separately from the row. -/

@[expose] public section
namespace Sharp.Fixed.Cert.Direct.NatLoss
open IID.Middle

def S : Nat := 10^40
def fieldAt (x bits : Nat) := Nat.mod (Nat.shiftRight x bits) (2^144)
def up (x y : Nat) := Nat.div (Nat.add (Nat.mul x y) (S-1)) S
def down (x y : Nat) := Nat.div (Nat.mul x y) S

def testCell (p w slope offset theta err c : Nat) :=
  let high := Nat.add (Nat.add (up theta (fieldAt c 144)) (up err (fieldAt c 288)))
                        (Nat.add (fieldAt c 432) w)
  let low := Nat.add (down w (Nat.add (down slope (fieldAt c 0)) offset)) S
  Nat.ble (Nat.mul p (Nat.sub high low)) (Nat.mul S (fieldAt c 576))

def testRow (cs : List Nat) (b : Nat) :=
  cs.all (testCell (fieldAt b 0) (fieldAt b 144) (fieldAt b 288)
    (fieldAt b 432) (fieldAt b 576) (fieldAt b 720))

def theta (b : Bin) := (Q.exact half).add (b.k.byNat 12)
def err (d : Box) (b : Bin) := (Q.exact Q.scale).sub (b.k.sub d.l).ex

structure CellReady (d : Box) (e : Entry) (c : Nat) : Prop where
  x : e.node.x = fieldAt c 0
  profit : (prof d e.node).hi = fieldAt c 144
  lateHi : (late d e.node).hi = fieldAt c 288
  fixed : (pair d e.node).hi - (neg d e.node).lo + Q.scale = fieldAt c 432
  loss : e.loss = fieldAt c 576
  ordered : (prof d e.node).lo ≤ (prof d e.node).hi
  lateOrder : (late d e.node).lo ≤ (late d e.node).hi

structure BinReady (d : Box) (b : Bin) (r : Nat) : Prop where
  p : b.p = fieldAt r 0
  weight : Fit.weight d b = fieldAt r 144
  slope : (Coeff.slope d b).lo = fieldAt r 288
  offset : (Coeff.offset d b).lo + Q.scale = fieldAt r 432
  thetaHi : (theta b).hi = fieldAt r 576
  errHi : (err d b).hi = fieldAt r 720
  thetaOrder : 0 ≤ (theta b).lo ∧ (theta b).lo ≤ (theta b).hi
  errOrder : (err d b).lo ≤ (err d b).hi
  slopeOrder : (Coeff.slope d b).lo ≤ (Coeff.slope d b).hi
  offOrder : (Coeff.offset d b).lo ≤ (Coeff.offset d b).hi

private theorem upper {x y : Q} {a b : Nat} (hx : x.hi = a) (hy : y.hi = b)
    (ho : x.lo ≤ x.hi) (hp : y.lo ≤ y.hi) (hs : 0 ≤ x.lo ∨ 0 ≤ y.lo) :
    (x.mul y).hi = up a b := by
  have hl : x.lo*y.lo ≤ x.hi*y.hi := by
    rcases hs with h|h
    · exact (mul_le_mul_of_nonneg_left hp h).trans
        (mul_le_mul_of_nonneg_right ho (by omega))
    · exact (mul_le_mul_of_nonneg_right ho h).trans
        (mul_le_mul_of_nonneg_left hp (by omega))
  simp only [Q.mul,max_eq_right (mul_le_mul_of_nonneg_left hp (by omega : 0 ≤ x.hi)),
    max_eq_right (max_le hl (mul_le_mul_of_nonneg_right ho (by omega : 0 ≤ y.hi)))]
  rw [hx,hy]
  change Q.ceil ((a:ℤ)*b) Q.scale = (↑((a*b+(S-1))/S) : ℤ)
  rw [← Nat.cast_mul]
  unfold Q.ceil Q.scale S
  omega

private theorem low {x y : Q} (hx : x.lo ≤ x.hi) (hy : y.lo ≤ y.hi)
    (hs : (0 ≤ x.lo ∧ x.lo = x.hi) ∨ (0 ≤ y.lo ∧ y.lo = y.hi)) :
    (x.mul y).lo = x.lo*y.lo/Q.scale := by
  simp only [Q.mul]
  rcases hs with ⟨h,e⟩|⟨h,e⟩
  · rw [← e,min_self,min_eq_left (mul_le_mul_of_nonneg_left hy h)]
  · simp only [← e,min_self,min_eq_left (mul_le_mul_of_nonneg_right hx h)]

private theorem shifted (w s x v : Nat) :
    (w:ℤ) * ((s:ℤ)*x/Q.scale + (v-Q.scale)) / Q.scale + w =
      (down w (down s x + v) : ℤ) := by
  change _ = (↑((w*(s*x/S+v))/S) : ℤ)
  push_cast
  rw [← add_sub_assoc,mul_sub]
  unfold S Q.scale
  push_cast
  omega

variable {d : Box} {e : Entry} {c r : Nat} {b : Bin}

private theorem line_eq (h : CellReady d e c) (k : BinReady d b r) :
    line d b e.node.x + (fieldAt r 144 : ℤ) =
      down (fieldAt r 144) (down (fieldAt r 288) (fieldAt c 0) + fieldAt r 432) := by
  have hx : 0 ≤ e.node.x := by rw [h.x]; omega
  have hw : 0 ≤ Fit.weight d b := by rw [k.weight]; omega
  have hr := low (y:=Q.exact e.node.x) k.slopeOrder le_rfl (.inr ⟨hx,rfl⟩)
  have hz : ((Coeff.slope d b).mul (Q.exact e.node.x)).lo ≤
      ((Coeff.slope d b).mul (Q.exact e.node.x)).hi := by
    rw [hr]
    simp only [Q.mul,Q.exact,min_self,max_self,max_eq_right (mul_le_mul_of_nonneg_right k.slopeOrder hx)]
    exact Q.val_le.mp (((Q.val_ediv_le (by decide : 0 < Q.scale)).trans
      (div_le_div_of_nonneg_right (Q.val_le.mpr (mul_le_mul_of_nonneg_right k.slopeOrder hx))
        Q.scale_pos.le)).trans (Q.le_val_ceil (by decide)))
  unfold line
  rw [low (x:=Q.exact (Fit.weight d b))
    (y:=((Coeff.slope d b).mul (Q.exact e.node.x)).add (Coeff.offset d b))
    le_rfl (add_le_add hz k.offOrder) (.inl ⟨hw,rfl⟩)]
  simp only [Q.add,hr]
  simp only [Q.exact,k.weight,k.slope,h.x,eq_sub_of_add_eq k.offset]
  exact shifted _ _ _ _

theorem accept_of_test (h : CellReady d e c) (k : BinReady d b r)
    (ht : testCell (fieldAt r 0) (fieldAt r 144) (fieldAt r 288) (fieldAt r 432)
      (fieldAt r 576) (fieldAt r 720) c = true) :
    accept d b (line d b) e = true := by
  have h₁ := upper k.thetaHi h.profit k.thetaOrder.2 h.ordered (.inl k.thetaOrder.1)
  have h₂ := upper k.errHi h.lateHi k.errOrder h.lateOrder
    (.inr (le_max_right _ _))
  let hi := up (fieldAt r 576) (fieldAt c 144) + up (fieldAt r 720) (fieldAt c 288) +
    (fieldAt c 432 + fieldAt r 144)
  let lo := down (fieldAt r 144) (down (fieldAt r 288) (fieldAt c 0) + fieldAt r 432) + S
  have hv : max 0 ((score d b e.node).hi - line d b e.node.x) = (↑(hi-lo) : ℤ) := by
    change max 0 ((((theta b).mul (prof d e.node)).hi + -(neg d e.node).lo +
      ((err d b).mul (late d e.node)).hi + (pair d e.node).hi) - _) = _
    rw [h₁,h₂]
    have := line_eq h k
    have := h.fixed
    unfold hi lo S
    unfold Q.scale at *
    omega
  have hc : fieldAt r 0 * (hi-lo) ≤ S * fieldAt c 576 := Nat.ble_eq.mp ht
  simp only [accept,decide_eq_true_eq,Q.mul,Q.exact,max_self,hv,k.p,h.loss]
  rw [← Nat.cast_mul]
  unfold Q.ceil Q.scale
  unfold S at hc
  omega

theorem row_of_test {cs : List Nat} {g : Grid} (k : BinReady d b r)
    (hc : ∀ i < g.n, ∃ c ∈ cs, CellReady d (g.get i) c) (ht : testRow cs r = true) :
    rowOK d g b (line d b) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  obtain ⟨c,hm,h⟩ := hc i (List.mem_range.mp hi)
  exact accept_of_test h k (List.all_eq_true.mp ht c hm)

end Sharp.Fixed.Cert.Direct.NatLoss
