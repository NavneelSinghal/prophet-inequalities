module

public import ProphetSecretary.Proofs.Fixed.CertUnrolledExp

/-! Exact signed endpoints for the two fixed-offer checks. A sign hint
may be used only after the comparison that makes subtraction exact. -/
@[expose] public section
namespace Sharp.Fixed.Cert.Sign
open IID.Middle NatHorner

def val (s : Bool) (x : ℕ) : ℤ := if s then -(x:ℤ) else x
def Has (s : Bool) (x : ℤ) (m : ℕ) : Prop := x = val s m

variable {x y : ℤ} {a b : ℕ} {s t : Bool}

theorem input (a : ℕ) : Has false (a:ℤ) a := rfl
theorem opp (h : Has s x a) : Has (!s) (-x) a := by
  cases s <;> simp_all [Has,val]
theorem times (h : Has s x a) (k : Has t y b) :
    Has (s ^^ t) (x*y) (Nat.mul a b) := by
  change Has _ _ (a*b)
  cases s <;> cases t <;> simp_all [Has,val]
theorem plus (h : Has s x a) (k : Has s y b) :
    Has s (x+y) (Nat.add a b) := by
  change Has _ _ (a+b)
  cases s <;> simp_all [Has,val]
  omega
theorem diff (h : Has s x a) (k : Has (!s) y b) (g : Nat.ble b a = true) :
    Has s (x+y) (Nat.sub a b) := by
  change Has _ _ (a-b)
  have := Nat.le_of_ble_eq_true g
  cases s <;> simp_all [Has,val] <;> omega
theorem diff' (h : Has (!s) x a) (k : Has s y b) (g : Nat.ble a b = true) :
    Has s (x+y) (Nat.sub b a) := add_comm y x ▸ diff k h g

def lesser (a b : ℕ) := Nat.sub a (Nat.sub a b)
def greater (a b : ℕ) := Nat.add a (Nat.sub b a)
theorem least (h : Has s x a) (k : Has t y b) :
    Has (s || t) (min x y)
      (if s then if t then greater a b else a else if t then b else lesser a b) := by
  have lm : lesser a b = min a b := by change a-(a-b) = _; omega
  have gm : greater a b = max a b := by change a+(b-a) = _; omega
  cases s <;> cases t <;> simp_all [Has,val]
theorem most (h : Has s x a) (k : Has t y b) :
    Has (s && t) (max x y)
      (if s then if t then lesser a b else b else if t then a else greater a b) := by
  have lm : lesser a b = min a b := by change a-(a-b) = _; omega
  have gm : greater a b = max a b := by change a+(b-a) = _; omega
  cases s <;> cases t <;> simp_all [Has,val]

def up (a b : ℕ) := Nat.div (Nat.add a (Nat.sub b 1)) b
theorem up_cast (a b : ℕ) : (up a b : ℤ) = Q.ceil (a:ℤ) b := by
  cases b with
  | zero => change (((a+(0-1))/0 : ℕ):ℤ) = _; simp [Q.ceil]
  | succ b => exact ceil_cast a _ (Nat.succ_pos b)

theorem divide (h : Has s x a) (k : Has false y b) :
    Has s (x/y) (if s then up a b else Nat.div a b) := by
  cases s
  · change Has false _ (a/b)
    simp_all [Has,val,Int.natCast_ediv]
  · simp_all [Has,val,up_cast,Q.ceil]

theorem ceil (h : Has s x a) (k : Has false y b) :
    Has s (Q.ceil x y) (if s then Nat.div a b else up a b) := by
  cases s
  · simp_all [Has,val,up_cast]
  · change Has true _ (a/b)
    simp_all [Has,val,Q.ceil,Int.natCast_ediv]

def poly (s : Bool) (a : ℕ) := if s then polyNeg a else polyPos a
theorem numerator (h : Has s x a) (g : Nat.ble a S = true) :
    Q.expNum x Q.scale 37 = (poly s a : ℤ) := by
  unfold Has at h
  subst x
  cases s <;> simp only [poly,val,Bool.false_eq_true,↓reduceIte]
  · exact numeratorPos a
  · exact numeratorNeg g

theorem exLo (h : Has s x a) (g : Nat.ble a S = true)
    (k : Nat.ble 1 (Nat.div (poly s a) den) = true) :
    Has false (Q.exact x).ex.lo (Nat.sub (Nat.div (poly s a) den) 1) := by
  change (Q.exact x).ex.lo = (((poly s a / den - 1 : ℕ)):ℤ)
  have hv : 1 ≤ poly s a / den := Nat.le_of_ble_eq_true k
  rw [lower (numerator h g),Int.ofNat_sub hv]
  rfl

theorem exHi (h : Has s x a) (g : Nat.ble a S = true) :
    Has false (Q.exact x).ex.hi (Nat.add (up (poly s a) den) 1) :=
  upper (numerator h g)

end Sharp.Fixed.Cert.Sign
