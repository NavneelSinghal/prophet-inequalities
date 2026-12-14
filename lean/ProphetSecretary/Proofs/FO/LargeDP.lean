module

public import ProphetSecretary.Proofs.FO.LargeNode
public import ProphetSecretary.Proofs.FO.LargeLogDefs
import Mathlib.Tactic.Ring

/-! Division-free certificate for the suffix recursion, free-order.tex
Appendix A.5. A row supplies proposed integer suffix bounds. The ceiling
on a potentially negative correction is tested by cross multiplication. -/

@[expose] public section

namespace Sharp.FO.Large

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div

def smallNat (v : ℕ) : ℕ :=
  let v2 := v *ₙ v /ₙ scale
  let v3 := v2 *ₙ v /ₙ scale
  let v4 := v3 *ₙ v /ₙ scale
  let v5 := v4 *ₙ v /ₙ scale
  let v6 := v5 *ₙ v /ₙ scale
  let v7 := v6 *ₙ v /ₙ scale
  let v8 := v7 *ₙ v /ₙ scale
  let v9 := v8 *ₙ v /ₙ scale
  let v10 := v9 *ₙ v /ₙ scale
  let v11 := v10 *ₙ v /ₙ scale
  let v12 := v11 *ₙ v /ₙ scale
  let v13 := v12 *ₙ v /ₙ scale
  let v14 := v13 *ₙ v /ₙ scale
  let v15 := v14 *ₙ v /ₙ scale
  v /ₙ 1 +ₙ (v2 /ₙ 2 +ₙ (v3 /ₙ 3 +ₙ (v4 /ₙ 4 +ₙ (v5 /ₙ 5 +ₙ (v6 /ₙ 6 +ₙ (v7 /ₙ 7 +ₙ (v8 /ₙ 8 +ₙ (v9 /ₙ 9 +ₙ (v10 /ₙ 10 +ₙ (v11 /ₙ 11 +ₙ (v12 /ₙ 12 +ₙ (v13 /ₙ 13 +ₙ (v14 /ₙ 14 +ₙ (v15 /ₙ 15 +ₙ 0))))))))))))))


def lossNat (x : ℕ) : ℕ :=
  let i := x /ₙ step
  let v := Nat.mod x step *ₙ scale /ₙ (scale -ₙ i *ₙ step)
  lookup i +ₙ smallNat v

theorem lossNat_eq (u : ℕ) : lossNat u = loss u := by rfl

def level (l r : Node) : Level :=
  let u := A *ₙ (r.C -ₙ l.C) /ₙ (r.x -ₙ l.x)
  ⟨u, lossNat u⟩

/-- Two natural number parts of an exact signed block score. -/
def plus (B c : ℕ) (l r : Node) (v : Level) : ℕ :=
  (r.x -ₙ l.x) *ₙ v.H *ₙ scale^2 +ₙ B *ₙ (r.P *ₙ (v.H -ₙ r.hb) +ₙ l.x *ₙ c *ₙ (v.u -ₙ l.b))

def minus (B c : ℕ) (l r : Node) (v : Level) : ℕ :=
  B *ₙ (l.P *ₙ (v.H -ₙ l.hb) +ₙ r.x *ₙ c *ₙ (v.u -ₙ r.b))

theorem split_block (B c : ℕ) (l r : Node) (v : Level) :
    block B c l r v = (plus B c l r v : ℤ) - minus B c l r v := by
  change block B c l r v =
    (((r.x-l.x)*v.H*scale^2 + B*(r.P*(v.H-r.hb) + l.x*c*(v.u-l.b)) : ℕ) : ℤ)
    - ((B*(l.P*(v.H-l.hb) + r.x*c*(v.u-r.b)) : ℕ) : ℤ)
  unfold block R
  push_cast
  ring

/-- A whole block with no partial cell correction. -/
def basic (B c : ℕ) (l r : Node) : Bool :=
  let v := level l r
  Nat.ble (r.D +ₙ plus B c l r v +ₙ err) (l.D +ₙ minus B c l r v)

/-- [l,r] is the complete block. The test removes the cell [a,b]
leaving [s,t]. Offsets from the two absolute error bounds are separate. -/
def charged (B c : ℕ) (l r a b s t : Node) : Bool :=
  let v := level l r
  let w := level s t
  let lhs := r.D +ₙ plus B c l r v +ₙ 3 *ₙ err +ₙ plus B c a b w +ₙ minus B c a b v
  let rhs := l.D +ₙ minus B c l r v +ₙ minus B c a b w +ₙ plus B c a b v
  let add := plus B c s t v +ₙ minus B c s t w +ₙ 2 *ₙ err
  let sub := minus B c s t v +ₙ plus B c s t w
  Nat.ble (lhs *ₙ (t.x -ₙ s.x) +ₙ add *ₙ (b.x -ₙ a.x)) (rhs *ₙ (t.x -ₙ s.x) +ₙ sub *ₙ (b.x -ₙ a.x))

def checkPair (B c : ℕ) (l l' r' r : Node) : Bool :=
  basic B c l r && charged B c l r l l' l' r && charged B c l r r' r l r'

def checkLine (B c : ℕ) (l l' : Node) : Node → List Node → Bool
  | _, [] => true
  | r', r :: rs => checkPair B c l l' r' r && checkLine B c l l' r rs

def checkDP (B c : ℕ) : List Node → Bool
  | [] => true
  | [_] => true
  | l :: a :: rest => basic B c l a && checkLine B c l a a rest && checkDP B c (a :: rest)


/-- Splitting a long row into separate kernel reductions limits peak memory.
The number of entries checked is independent of the chosen chunk size. -/
def checkSpan (B c : ℕ) : ℕ → List Node → Bool
  | 0, _ => true
  | _+1, [] => true
  | _+1, [_] => true
  | n+1, l :: a :: rest =>
      basic B c l a && checkLine B c l a a rest && checkSpan B c n (a :: rest)

theorem check_join {B c : ℕ} (n : ℕ) (xs : List Node)
    (h : checkSpan B c n xs = true) (t : checkDP B c (xs.drop n) = true) :
    checkDP B c xs = true := by
  induction n generalizing xs with
  | zero => exact t
  | succ n ih =>
    match xs with
    | [] | [_] => rfl
    | l :: a :: rest =>
      rw [checkSpan,Bool.and_eq_true] at h
      rw [checkDP,Bool.and_eq_true]
      exact ⟨h.1,ih _ h.2 t⟩


end Sharp.FO.Large
