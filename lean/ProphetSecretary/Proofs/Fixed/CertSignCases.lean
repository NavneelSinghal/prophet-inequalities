module

public import ProphetSecretary.Proofs.Fixed.CertSignLogic

/- Concrete signs keep the kernel from unfolding open divisions while
comparing the types of consecutive proofs. -/
@[expose] public section
namespace Sharp.Fixed.Cert.Sign
open IID.Middle
variable {x y : ℤ} {a b : ℕ}

theorem minSelf {s : Bool} (h : Has s x a) : Has s (min x x) a := by simpa using h
theorem maxSelf {s : Bool} (h : Has s x a) : Has s (max x x) a := by simpa using h

theorem divide0 (h : Has false x a) (k : Has false y b) :
    Has false (x/y) (Nat.div a b) := divide h k

theorem ceil0 (h : Has false x a) (k : Has false y b) :
    Has false (Q.ceil x y) (up a b) := ceil h k

theorem divide1 (h : Has true x a) (k : Has false y b) :
    Has true (x/y) (up a b) := divide h k

theorem ceil1 (h : Has true x a) (k : Has false y b) :
    Has true (Q.ceil x y) (Nat.div a b) := ceil h k

theorem least00 (h : Has false x a) (k : Has false y b) :
    Has false (min x y) (lesser a b) := least h k

theorem most00 (h : Has false x a) (k : Has false y b) :
    Has false (max x y) (greater a b) := most h k

theorem least01 (h : Has false x a) (k : Has true y b) :
    Has true (min x y) b := least h k

theorem most01 (h : Has false x a) (k : Has true y b) :
    Has false (max x y) a := most h k

theorem least10 (h : Has true x a) (k : Has false y b) :
    Has true (min x y) a := least h k

theorem most10 (h : Has true x a) (k : Has false y b) :
    Has false (max x y) b := most h k

theorem least11 (h : Has true x a) (k : Has true y b) :
    Has true (min x y) (greater a b) := least h k

theorem most11 (h : Has true x a) (k : Has true y b) :
    Has true (max x y) (lesser a b) := most h k

end Sharp.Fixed.Cert.Sign
