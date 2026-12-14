module

public import ProphetSecretary.Proofs.Fixed.DirectCertCornerTime

/-! The two prices at a midpoint do not depend on rank. Sort them once.
At a given rank the weight is rounded down at each midpoint, but we
can accumulate the weighted prices exactly before the final division. -/
@[expose] public section
namespace Sharp.Fixed.Cert.Direct.Sweep
open IID.Middle DirectCheck Table

structure Tag where
  y : ℤ
  t : ℤ
  w : ℤ

structure Probe where
  y : ℤ
  w : ℤ

def first (l a t : ℤ) : Tag := ⟨(uBox l a t).lo, t, t⟩
def second (l a t : ℤ) : Tag := ⟨(vBox l a t).lo, t, Q.scale-t⟩
def tags (l a t : ℤ) : List Tag := [first l a t, second l a t]

/-- Merge the two time streams. The depth argument makes the definition
reducible by the kernel. Every fallback still preserves all entries. -/
def combine : ℕ → List Tag → List Tag → List Tag
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, x::xs, [] => x::xs
  | n+1, x::xs, y::ys =>
    if x.y ≥ y.y then x :: combine n xs (y::ys)
    else y :: combine n (x::xs) ys

theorem combine_perm (n : ℕ) (xs ys : List Tag) :
    (combine n xs ys).Perm (xs ++ ys) := by
  induction n generalizing xs ys with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    cases xs with
    | nil => exact List.Perm.refl _
    | cons x xs =>
      cases ys with
      | nil => simp [combine]
      | cons y ys =>
        rw [combine]
        split
        · exact (ih _ _).cons _
        · exact ((ih _ _).cons _).trans List.perm_middle.symm

def order (l a : ℤ) (m : ℕ) :=
  let ts := ((List.range m).map (stamp m)).reverse
  combine (2*m) (ts.map (first l a)) (ts.map (second l a))

theorem order_perm (l a : ℤ) (m : ℕ) : (order l a m).Perm
    ((List.range m).flatMap (fun i => tags l a (stamp m i))) := by
  have pair (ts : List ℤ) :
      (ts.map (first l a) ++ ts.map (second l a)).Perm (ts.flatMap (tags l a)) := by
    induction ts with
    | nil => exact List.Perm.refl _
    | cons t ts ih =>
      simp only [List.map_cons,List.cons_append,List.flatMap_cons]
      exact ((List.perm_middle.trans (ih.cons _)).cons _)
  refine (combine_perm _ _ _).trans ((pair _).trans ?_)
  refine (List.Perm.flatMap_right _ (List.reverse_perm _)).trans ?_
  rw [List.flatMap_map]

def Tag.probe (ρ : Q) (p : Tag) : Probe :=
  ⟨p.y, max 0 (((wt ρ p.t).ex.mul (Q.exact p.w)).lo)⟩

def Probe.gain (x : ℤ) (p : Probe) := max 0 (p.w * (p.y - x))

def total (m : ℕ) (extra : Q) (x v : ℤ) :=
  v / (Q.scale * m) + (extra.mul (Q.exact x)).lo

end Sharp.Fixed.Cert.Direct.Sweep
