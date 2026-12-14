module

public import ProphetSecretary.Proofs.Fixed.CertSign
public import ProphetSecretary.Proofs.Fixed.CertNodeInputs

/-! The sign-specific comparison rules used to check a fixed-offer node.
A sign is a hint. Every subtraction and branch has a separate premise. -/
@[expose] public section
namespace Sharp.Fixed.Cert.Sign
open IID.Middle

variable {x y : ℤ} {s t : Bool} {a b : ℕ}

theorem arg (x : ℤ) (h : decide (0 ≤ x) = true) : Has false x x.toNat := by
  simpa [Has,val] using (Int.toNat_of_nonneg (of_decide_eq_true h)).symm

theorem minus (h : Has s x a) (k : Has (!s) y b) :
    Has s (x-y) (Nat.add a b) := by
  rw [sub_eq_add_neg]
  exact plus h (by simpa using opp k)

theorem subLeft (h : Has s x a) (k : Has s y b) (g : Nat.ble b a = true) :
    Has s (x-y) (Nat.sub a b) := by
  rw [sub_eq_add_neg]
  exact diff h (opp k) g

theorem subRight (h : Has s x a) (k : Has s y b) (g : Nat.ble a b = true) :
    Has (!s) (x-y) (Nat.sub b a) := by
  rw [sub_eq_add_neg]
  exact diff' (by simpa using h) (opp k) g

def leTest (s t : Bool) (a b : ℕ) :=
  if s then if t then Nat.ble b a else true
  else if t then Nat.beq (Nat.add a b) 0 else Nat.ble a b

def sameTest (s t : Bool) (a b : ℕ) :=
  if s == t then Nat.beq a b else Nat.beq (Nat.add a b) 0

def Checks (p : Prop) (b : Bool) : Prop := p ↔ b = true

theorem leCheck (h : Has s x a) (k : Has t y b) :
    Checks (x ≤ y) (leTest s t a b) := by
  cases s <;> cases t <;> simp_all [Checks,Has,val,leTest]
  omega

theorem ltCheck (h : Has s x a) (k : Has t y b) :
    Checks (x < y) (!(leTest t s b a)) := by
  simpa [Checks] using (not_congr (leCheck k h : y ≤ x ↔ _))

theorem eqCheck (h : Has s x a) (k : Has t y b) :
    Checks (x = y) (sameTest s t a b) := by
  cases s <;> cases t <;> simp_all [Checks,Has,val,sameTest]

variable {p q : Prop} {c d e f : Bool}

theorem andCheck (h : Checks p c) (k : Checks q d) : Checks (p ∧ q) (c && d) := by
  simp [Checks, show p ↔ _ from h, show q ↔ _ from k]
theorem orCheck (h : Checks p c) (k : Checks q d) : Checks (p ∨ q) (c || d) := by
  simp [Checks, show p ↔ _ from h, show q ↔ _ from k]
theorem trueCheck (h : c = d) : Checks (c = true) d := by simp [Checks,h]
theorem decCheck [Decidable p] (h : Checks p c) : decide p = c := by
  apply Bool.eq_iff_iff.mpr
  simpa using (show p ↔ _ from h)
theorem andBool (h : c = d) (k : e = f) : (c && e) = (d && f) := by rw [h,k]
theorem orBool (h : c = d) (k : e = f) : (c || e) = (d || f) := by rw [h,k]
theorem leftGuard (h : (c && d) = true) : c = true := (Bool.and_eq_true_iff.mp h).1
theorem rightGuard (h : (c && d) = true) : d = true := (Bool.and_eq_true_iff.mp h).2
theorem checked (h : Checks p c) (g : c = true) : p := h.mpr g

variable [Decidable p]
theorem chooseYes (h : Checks p c) (g : c = true) (k : Has s x a) :
    Has s (if p then x else y) a := by rw [ite_eq_left (h.mpr g)]; exact k
theorem chooseNo (h : Checks p c) (g : (!c) = true) (k : Has s y a) :
    Has s (if p then x else y) a := by
  rw [ite_eq_right (show ¬ p by intro t; simp [h.mp t] at g)]
  exact k
theorem chooseTrue (h : Checks p c) (g : c = true) (k : d = f) :
    (if p then d else e) = f := by rw [ite_eq_left (h.mpr g)]; exact k
theorem chooseFalse (h : Checks p c) (g : (!c) = true) (k : e = f) :
    (if p then d else e) = f := by
  rw [ite_eq_right (show ¬ p by intro t; simp [h.mp t] at g)]
  exact k

variable {l r : Q}
theorem loYes (h : Checks p c) (g : c = true) (k : Has s l.lo a) :
    Has s (if p then l else r).lo a := by rw [ite_eq_left (h.mpr g)]; exact k
theorem hiYes (h : Checks p c) (g : c = true) (k : Has s l.hi a) :
    Has s (if p then l else r).hi a := by rw [ite_eq_left (h.mpr g)]; exact k
theorem loNo (h : Checks p c) (g : (!c) = true) (k : Has s r.lo a) :
    Has s (if p then l else r).lo a := by
  rw [ite_eq_right (show ¬ p by intro t; simp [h.mp t] at g)]
  exact k
theorem hiNo (h : Checks p c) (g : (!c) = true) (k : Has s r.hi a) :
    Has s (if p then l else r).hi a := by
  rw [ite_eq_right (show ¬ p by intro t; simp [h.mp t] at g)]
  exact k

end Sharp.Fixed.Cert.Sign
