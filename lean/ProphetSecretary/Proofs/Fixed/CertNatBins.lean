module

public import ProphetSecretary.Proofs.Fixed.CertFastBins
import Mathlib.Tactic.Ring

/-! Packed natural-number sweep. A zero state is failure, and a positive
state is one more than the accumulated credit. Shifting the signed offset by
one unit adds exactly the weight to the rounded score. -/

@[expose] public section
namespace Sharp.Fixed.Cert.NatBins
open IID.Middle

def S : ℕ := 10000000000000000000000000000000000000000
def get (x bits : ℕ) := Nat.mod (Nat.shiftRight x bits) 22300745198530623141535718272648361505980416
def up (x y : ℕ) := Nat.div (Nat.add (Nat.mul x y) (S-1)) S
def down (x y : ℕ) := Nat.div (Nat.mul x y) S

def params (b : ℕ) : Fast.Params :=
  ⟨get b 0, get b 144, get b 288, (get b 432 : ℤ) - Q.scale, get b 576, get b 720⟩

def row (c : ℕ) : Fast.Row :=
  ⟨get c 0, get c 144, get c 288, get c 432, get c 576, get c 720⟩

def test (b c state : ℕ) : Bool :=
  let w := get b 144
  let lhs := Nat.add (Nat.add 10000000000000000000000000000000001 w)
    (Nat.add (up (get b 576) (get c 288)) (up (get b 720) (get c 576)))
  let rhs := Nat.add (down w (Nat.add (down (get b 288) (get c 0)) (get b 432)))
    (Nat.add (get c 432) state)
  Nat.ble lhs rhs

def gain (b c : ℕ) :=
  let cap := 5*S
  let rate := Nat.sub cap (Nat.sub cap (Nat.div (Nat.mul (get c 720) S) (get b 0)))
  down (Nat.sub (get c 144) (get c 0)) rate

def advance (b state c : ℕ) :=
  if Nat.ble 1 state && test b c state then Nat.add state (gain b c) else 0

def part (cells : List ℕ) (left right b : ℕ) :=
  Nat.beq (cells.foldl (advance b) (Nat.add (get b right) 1)) (Nat.add (get b left) 1)

/-- Check adjacent endpoints once for all bins, in increasing order of mark. -/
def edges (y : ℕ) : ℕ → List ℕ → Bool
  | x, [] => Nat.beq x y
  | x, c::cs => Nat.beq (get c 0) x && Nat.ble x (get c 144) && edges y (get c 144) cs

private theorem castS : (S : ℤ) = Q.scale := by decide

private theorem down_eq (x y : ℕ) :
    (down x y : ℤ) = (x:ℤ)*y/Q.scale := by
  change (((x*y/S : ℕ) : ℤ)) = _
  rw [Int.natCast_ediv,Int.natCast_mul,castS]

private theorem up_eq (x y : ℕ) :
    (up x y : ℤ) = Q.ceil ((x:ℤ)*y) Q.scale := by
  change (((x*y+(S-1))/S : ℕ) : ℤ) = _
  rw [Int.natCast_ediv,Int.natCast_add,Int.natCast_mul,Int.ofNat_sub (by decide : 1 ≤ S),
    castS,Q.ceil]
  rw [show Q.scale = 10000000000000000000000000000000000000000 by decide]
  omega

private theorem shifted (w slope x z : ℕ) :
    (down w (down slope x + z) : ℤ) =
      (w:ℤ)*((slope:ℤ)*x/Q.scale+((z:ℤ)-Q.scale))/Q.scale+w := by
  rw [down_eq,Int.natCast_add,down_eq]
  rw [← Int.add_mul_ediv_right _ (w:ℤ) (by decide : Q.scale ≠ 0)]
  congr 1
  ring

theorem test_sound {b c B : ℕ} (ht : test b c (B+1) = true) :
    Fast.test (params b) (row c) B = true := by
  change Nat.ble ((10000000000000000000000000000000001 + get b 144) +
    (up (get b 576) (get c 288) + up (get b 720) (get c 576)))
    (down (get b 144) (down (get b 288) (get c 0) + get b 432) +
      (get c 432 + (B+1))) = true at ht
  have h := Int.ofNat_le.mpr (Nat.ble_eq.mp ht)
  simp only [Int.natCast_add,Nat.cast_ofNat,up_eq,shifted] at h
  unfold Fast.test
  apply decide_eq_true
  simp only [params,row]
  rw [show margin = 10000000000000000000000000000000000 by decide]
  omega

theorem gain_eq {c : ℕ} (b B : ℕ) (h : get c 0 ≤ get c 144) :
    ((B + gain b c : ℕ) : ℤ) = Fast.advance (params b) (row c) B := by
  have hmin (k v : ℕ) : Nat.sub k (Nat.sub k v) = min k v := by
    change k - (k-v) = _
    omega
  simp only [Fast.advance,params,row,gain,Int.natCast_add,down_eq,hmin]
  change (B : ℤ) + (↑(get c 144 - get c 0) *
    (↑(min (5*S) (get c 720*S/get b 0)) : ℤ)) / Q.scale = _
  rw [Int.ofNat_sub h,Nat.cast_min,Int.natCast_ediv,Int.natCast_mul,
    Int.natCast_mul,castS,Nat.cast_ofNat]

private theorem sweep {x y b B C : ℕ} {cs : List ℕ} (he : edges y x cs = true)
    (hs : cs.reverse.foldl (advance b) (C+1) = B+1) :
    Fast.sweep (params b) (y,C) (cs.map row) = some (↑x,↑B) := by
  induction cs generalizing x B with
  | nil =>
    simp only [edges,Nat.beq_eq] at he
    simp only [List.reverse_nil,List.foldl_nil,Nat.add_right_cancel_iff] at hs
    subst x B
    rfl
  | cons c cs ih =>
    simp only [edges,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at he
    obtain ⟨⟨rfl,hxy⟩,ht⟩ := he
    rw [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil] at hs
    cases h : cs.reverse.foldl (advance b) (C+1) with
    | zero => simp [h,advance] at hs
    | succ k =>
      rw [h,advance] at hs
      split at hs
      next hh =>
        have ht' := test_sound (Bool.and_eq_true_iff.mp hh).2
        have hb : Fast.advance (params b) (row c) k = B := by
          rw [← gain_eq b k hxy]
          change k + 1 + gain b c = B + 1 at hs
          omega
        rw [List.map_cons,Fast.sweep,ih ht h]
        simp only [Option.bind_eq_bind,Option.bind_some,ht',hb]
        simp [row]
      next => contradiction

theorem passes {x y b left right : ℕ} {cs : List ℕ}
    (he : edges y x cs = true) (hs : part cs.reverse left right b = true) :
    Fast.passes (params b) (cs.map row) x (get b left) y (get b right) = true := by
  unfold Fast.passes
  rw [sweep he (B := get b left) (b := b) (C := get b right) (Nat.beq_eq.mp hs)]
  exact beq_self_eq_true _

theorem checked {d : Box} {bin : Bin} {ns : List Node} {vs : List Values}
    {x y b left right : ℕ} {cs : List ℕ}
    (hp : Fast.paramsOK d bin (params b) = true)
    (hr : Fast.rowsOK d ns vs (cs.map row) = true)
    (he : edges y x cs = true) (hs : part cs.reverse left right b = true) :
    chunkPrepared d bin ns vs x (get b left) y (get b right) = true :=
  Fast.checked hp hr (passes he hs)

end Sharp.Fixed.Cert.NatBins
