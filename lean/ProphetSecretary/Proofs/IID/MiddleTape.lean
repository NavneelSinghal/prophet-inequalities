module

public import ProphetSecretary.Proofs.IID.MiddleModel

/-! A supplied table of Taylor coefficients can be verified one order at a
time. Each check reads previous coefficients directly from the table. -/
@[expose] public section
namespace Sharp.IID.Middle.Model

abbrev Tape (n : ℕ) := Fin n → Array Q

namespace Tape

variable {n : ℕ}

def series (c : Tape n) (k : ℕ) (i : Fin n) (j : ℕ) : Q :=
  if j ≤ k then (c i)[j]?.getD Series.zero else Series.zero

def expected (c : Tape n) (F : Field n) (T : Q) (X : Box n) (i : Fin n) : ℕ → Q
  | 0 => X i
  | k+1 => (Expr.jet k T (c.series k) (F i) k).byNat (k+1)

def checkAt (c : Tape n) (F : Field n) (T : Q) (X : Box n) (k : ℕ) (i : Fin n) : Bool :=
  let a := c.series k i k
  let b := c.expected F T X i k
  decide (a.lo = b.lo) && decide (a.hi = b.hi)

def check (c : Tape n) (F : Field n) (T : Q) (X : Box n) (k : ℕ) : Bool :=
  (List.finRange n).all (c.checkAt F T X k)

theorem check_iff {c : Tape n} {F : Field n} {T : Q} {X : Box n} {k : ℕ} :
    c.check F T X k = true ↔ ∀ i, c.checkAt F T X k i = true := by
  simp [check]

theorem checked {c : Tape n} {F : Field n} {T : Q} {X : Box n} {k : ℕ}
    (h : c.check F T X k = true) (i : Fin n) :
    c.series k i k = c.expected F T X i k := by
  have he := check_iff.mp h i
  unfold checkAt at he
  generalize c.series k i k = a, c.expected F T X i k = b at he ⊢
  cases a; cases b; simpa using he

theorem correct {c : Tape n} {F : Field n} {T : Q} {X : Box n} {k : ℕ}
    (h : ∀ j ≤ k, c.check F T X j = true) :
    compute F T X k = c.series k := by
  induction k with
  | zero =>
    funext i j
    cases j with
    | zero => exact (checked (h 0 le_rfl) i).symm
    | succ j => simp [compute, Series.const, series]
  | succ k ih =>
    have hk := ih fun j hj => h j (Nat.le_succ_of_le hj)
    funext i j
    rw [compute]
    dsimp only
    rw [hk]
    split
    · subst j
      exact (checked (h (k+1) le_rfl) i).symm
    · have he : j ≤ k ↔ j ≤ k + 1 := by omega
      simp only [series, he]

end Tape
end Sharp.IID.Middle.Model
