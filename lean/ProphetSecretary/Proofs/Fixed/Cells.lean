module
public import ProphetSecretary.Thresholds

/-! Exact rational check of the 610 rate cells from fix-num.tex:12–34
and verification/fixed/endpoints.py. At degree n, both recurrences use
the common denominator d^n n!. For expNum the sum ends at n−1, while
logNum includes the term at degree n. Integer cross multiplication
checks each strict comparison, including positivity of both denominators.
The links to the real polynomials are proved separately. -/

@[expose] public section

namespace Sharp.Fixed.Cutoff

structure Q where
  n : ℤ
  d : ℤ

def q (n d : ℤ) := Q.mk n d
instance : Add Q := ⟨fun a b => q (a.n*b.d+b.n*a.d) (a.d*b.d)⟩
instance : Mul Q := ⟨fun a b => q (a.n*b.n) (a.d*b.d)⟩
instance : Sub Q := ⟨fun a b => q (a.n*b.d-b.n*a.d) (a.d*b.d)⟩
instance : Div Q := ⟨fun a b => q (a.n*b.d) (a.d*b.n)⟩

def Q.lt (a b : Q) : Bool :=
  decide (0 < a.d) && decide (0 < b.d) && decide (a.n*b.d < b.n*a.d)

def one := q 1 1
def c := q 723 1000

def expNum (x d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (expNum x d n+x^n)*d*(n+1)

def logNum (x d : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => logNum x d n*d*(n+1:ℕ)+(-(x:ℤ))^n*x*n.factorial

def den (d : ℕ) := d^15 * Nat.factorial 15
def elo (x d : ℕ) := q (expNum x d 15) (den d)
def ehi (x d : ℕ) := q (expNum x d 15+2*x^15 : ℕ) (den d)
def logs (x d : ℕ) := q (logNum x d 15) (den d)

def cap (u z : Q) := (c-(one-c)*u)/(one-c*(one-z)+(one-c)*u*(one-z))

def check (i : ℕ) :=
  let lo := q i 1000
  let hi := q (i+1) 1000
  let u := (elo (9*i) 10000 - one)/lo
  let w := (ehi (9*(i+1)) 10000 - one)/hi
  let ql := one/ehi (i+1) 1000
  let qh := one/elo i 1000
  let hm := cap w qh
  let hM := cap u ql
  let t := ehi (i+1) 1000 - one
  let gap := u*(one+(one-qh)*hm)-t*hM-(one+t/q 2 1)*(logs (723*i) 1000000 / lo)
  Q.lt w (elo i 1000) && Q.lt (q 0 1) u && Q.lt u w && Q.lt w (q 2 1) &&
    Q.lt (q 49 100) ql && Q.lt (q 0 1) hm && Q.lt hm hM && Q.lt (q 1 10) gap

def run (i : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => run i n && check (i+n)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem allCells : run 40 610 = true := by decide +kernel

private theorem run_sound (i n : ℕ) (h : run i n = true) :
    ∀ j, i ≤ j → j < i+n → check j = true := by
  induction n with
  | zero => intro j h₁ h₂; omega
  | succ n ih =>
    rw [run, Bool.and_eq_true] at h
    intro j h₁ h₂
    rcases lt_or_eq_of_le (show j ≤ i+n by omega) with hj|hj
    · exact ih h.1 j h₁ hj
    · exact hj.symm ▸ h.2

theorem cell_ok {i : ℕ} (h₁ : 40 ≤ i) (h₂ : i < 650) : check i = true :=
  run_sound 40 610 allCells i h₁ h₂

end Sharp.Fixed.Cutoff
