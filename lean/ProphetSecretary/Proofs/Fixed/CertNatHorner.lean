module

public import ProphetSecretary.Proofs.IID.MiddleElementaryData
import Mathlib.Tactic.Ring

/-! The 37-term exponential used by both fixed-offer certificates.
Reverse the recurrence so a natural number multiplication suffices per
degree. For negative inputs each subtraction is exact on the unit interval. -/
@[expose] public section
namespace Sharp.Fixed.Cert.NatHorner
open IID.Middle

def S : ℕ := 10^40

def coeff : ℕ → ℕ
  | 0 => 1
  | n+1 => coeff n * S * (36-n)

def pos (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => coeff (n+1) + a * pos a n

def neg (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => coeff (n+1) - a * neg a n

private def horner (x : ℤ) : ℕ → ℤ
  | 0 => 1
  | n+1 => (coeff (n+1):ℤ) + x * horner x n

private theorem pos_eq (a n : ℕ) : (pos a n : ℤ) = horner a n := by
  induction n with
  | zero => simp [pos,horner]
  | succ n ih => rw [pos,horner,Int.natCast_add,Int.natCast_mul,ih]

private theorem neg_le (a n : ℕ) : neg a n ≤ coeff n := by
  cases n with
  | zero => exact le_rfl
  | succ n => rw [neg]; exact Nat.sub_le ..

private theorem neg_eq (a n : ℕ) (ha : a ≤ S) (hn : n ≤ 36) :
    (neg a n : ℤ) = horner (-(a:ℤ)) n := by
  induction n with
  | zero => simp [neg,horner]
  | succ n ih =>
    have h : a * neg a n ≤ coeff (n+1) := by
      rw [coeff,Nat.mul_comm a]
      exact (Nat.mul_le_mul (neg_le a n) ha).trans
        (Nat.le_mul_of_pos_right _ (by omega))
    rw [neg,horner,Int.ofNat_sub h,Int.natCast_mul,ih (by omega),neg_mul,sub_eq_add_neg]

private theorem partial_sum (x : ℤ) (i j : ℕ) (h : i+j=36) :
    Q.expNum x Q.scale 37 =
    37 * Q.scale * ((coeff i:ℤ) * Q.expNum x Q.scale j + x^j * horner x i) := by
  induction i generalizing j with
  | zero =>
    have hj : j=36 := by omega
    subst j
    rw [Q.expNum,coeff,horner]
    push_cast
    ring
  | succ i ih =>
    have eq : 36-i = j+1 := by omega
    rw [ih (j+1) (by omega),Q.expNum,pow_succ,horner,coeff,eq]
    push_cast
    rw [show (S : ℤ) = Q.scale by decide]
    ring

private theorem full (x : ℤ) :
    Q.expNum x Q.scale 37 = 37 * Q.scale * horner x 36 := by
  simpa only [show Q.expNum x Q.scale 0 = 0 from rfl,mul_zero,zero_add,pow_zero,one_mul] using
    partial_sum x 36 0 rfl

theorem positive (a : ℕ) :
    Q.expNum a Q.scale 37 = ((37 * S * pos a 36 : ℕ):ℤ) := by
  rw [full,Int.natCast_mul,Int.natCast_mul,pos_eq,show (S : ℤ) = Q.scale by decide]
  rfl

theorem negative {a : ℕ} (h : a ≤ S) :
    Q.expNum (-(a:ℤ)) Q.scale 37 = ((37 * S * neg a 36 : ℕ):ℤ) := by
  rw [full,Int.natCast_mul,Int.natCast_mul,neg_eq a 36 h le_rfl,show (S : ℤ) = Q.scale by decide]
  rfl

def den : ℕ := S^36 * Nat.factorial 37

theorem ceil_cast (a d : ℕ) (hd : 0 < d) :
    (((a + (d-1)) / d : ℕ) : ℤ) = Q.ceil (a:ℤ) d := by
  have hp : (0:ℤ) < d := by omega
  rw [Int.natCast_ediv,Int.natCast_add,Int.ofNat_sub hd,Q.ceil,
    Int.ediv_eq_iff_of_pos hp,neg_mul]
  have h := (Int.ediv_eq_iff_of_pos hp).mp (rfl : -(a:ℤ) / d = _)
  omega

private theorem denom :
    Q.seriesDen Q.scale 37 = (den:ℤ) * Q.scale := by decide +kernel

private theorem cancel (v : ℤ) :
    Q.scale * v / Q.seriesDen Q.scale 37 = v / den := by
  rw [denom,mul_comm Q.scale,Int.mul_ediv_mul_of_pos_left _ _ (by decide : 0 < Q.scale)]

theorem lower {x : Q} {v : ℕ} (h : Q.expNum x.lo Q.scale 37 = ↑v) :
    x.ex.lo = ((v / den : ℕ) : ℤ) - 1 := by
  simp only [Q.ex,h,cancel,Int.natCast_ediv]

theorem upper {x : Q} {v : ℕ} (h : Q.expNum x.hi Q.scale 37 = ↑v) :
    x.ex.hi = (((v + (den-1)) / den + 1 : ℕ) : ℤ) := by
  rw [Int.natCast_add,ceil_cast _ den (by decide +kernel)]
  simp only [Q.ex,h,Q.ceil,← mul_neg,cancel,Nat.cast_one]

end Sharp.Fixed.Cert.NatHorner
