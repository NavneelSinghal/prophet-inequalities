module

public import ProphetSecretary.Proofs.Windows.StripMomentMatch

/-! Fixed-length Horner evaluation and lane extraction for the kernel.
No grid or coefficient bounds are needed for the change of evaluator. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.PackedMoment.Lanes
open Finset PackedOrder Truncate
set_option exponentiation.threshold 8192
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace Fast

def unroll (f : ℕ → ℕ → ℕ) : ℕ :=
  f 0 (f 1 (f 2 (f 3 (f 4 (
  f 5 (f 6 (f 7 (f 8 (f 9 (
  f 10 (f 11 (f 12 (f 13 (f 14 (
  f 15 (f 16 (f 17 (f 18 (f 19 (
  f 20 (f 21 (f 22 (f 23 (f 24 0))))))))))))))))))))))))

private def fold (f : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, j => f j (fold f k (j+1))

private theorem unroll_eq (f : ℕ → ℕ → ℕ) : unroll f = fold f 25 0 := by rfl

def top (m j : ℕ) :=
  Nat.mul (Nat.land (Nat.shiftRight (Nat.shiftRight m (Nat.mul 80 j)) 40) 1099511627775)
    (Nat.mul (Nat.mul (Nat.pow 1000 (Nat.sub 24 j)) (Nat.add j 1)) (if j = 24 then 6 else 1))

def inject (m j : ℕ) :=
  Nat.add (Nat.mul (Nat.land (Nat.shiftRight m (Nat.mul 80 j)) 1099511627775)
    (Nat.mul (Nat.pow 1000 (Nat.sub 24 j)) (Nat.add 1 (Nat.mul (Nat.add j 1) (R^8)))))
    (Nat.shiftLeft (top m j) 5120)

def hornerStep (l r m j v : ℕ) :=
  let p := Nat.add (Nat.sub l 1) (Nat.mul (Nat.sub r l) R)
  Nat.land (Nat.add (Nat.mul v p) (inject m j)) mask

def scalarStep (r m j v : ℕ) :=
  Nat.add (Nat.mul v (Nat.sub r 1)) (top m j)

private theorem horner_eq (l r m n j : ℕ) :
    fold (hornerStep l r m) n j =
      loop l r n (fun i => t m (j+i)) (fun i => a m (j+i)) (fun i => c m (j+i)) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have h : inject m j = join (t m j) (a m j) (c m j) := (input_word m j).1
    rw [fold,loop,hornerStep,h,ih]
    simp only [Nat.add_zero,Nat.add_assoc,Nat.add_comm 1]
    rfl

private theorem scalar_eq (r m n j : ℕ) :
    fold (scalarStep r m) n j = scalar r n (fun i => c m (j+i)) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have h : top m j = c m j := (input_word m j).2
    rw [fold,scalar,scalarStep,h,ih]
    simp only [Nat.add_zero,Nat.add_assoc,Nat.add_comm 1]
    rfl

def adjusted (l r m : ℕ) :=
  let v := unroll (hornerStep l r m)
  let cs := Nat.shiftRight v 5120
  let d := Nat.sub (unroll (scalarStep r m)) (Nat.mod cs (R-1))
  Nat.add v (Nat.shiftLeft d 7040)

theorem adjusted_eq (l r m : ℕ) : adjusted l r m = raw l r m := by
  have hv : unroll (hornerStep l r m) = loop l r 25 (t m) (a m) (c m) := by
    rw [unroll_eq,horner_eq]
    simp only [Nat.zero_add]
  have hc : unroll (scalarStep r m) = scalar r 25 (c m) := by
    rw [unroll_eq,scalar_eq]
    simp only [Nat.zero_add]
  unfold adjusted
  rw [hv,hc]
  rfl

def lane (v j i : ℕ) :=
  Nat.shiftLeft (Nat.mul (Nat.land
    (Nat.shiftRight v (Nat.mul 320 (Nat.add i (Nat.mul 8 j)))) (R-1))
    (Nat.pow (1+2^768) (Nat.sub 6 i))) (Nat.mul 768 i)

def widen (v j : ℕ) :=
  let f := lane v j
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
    (f 0) (f 1)) (f 2)) (f 3)) (f 4)) (f 5)) (f 6)

theorem widen_eq (v j : ℕ) : widen v j = word v j := by
  have h (i : ℕ) : (digit v 320 (i+8*j) * (1+2^768)^(6-i)) <<< (768*i) = lane v j i := by rfl
  unfold word
  simp only [h,sum_range_succ,sum_range_zero,zero_add]
  rfl

end Fast

def encodedFast (l r m : ℕ) : Poly.Moments ℕ :=
  let v := Fast.adjusted l r m
  ⟨Fast.widen v 0,Fast.widen v 1,Fast.widen v 2⟩

theorem encodedFast_eq (l r m : ℕ) : encodedFast l r m = encoded l r m := by
  simp only [encodedFast,encoded,Fast.widen_eq,Fast.adjusted_eq]

end Sharp.Windows.StripDP.PackedMoment.Lanes
