module

public import ProphetSecretary.Proofs.Windows.StripKernelChain
public import ProphetSecretary.Proofs.Windows.StripMomentEncoded
public import ProphetSecretary.Proofs.Windows.StripMomentReceipt

/-! A table shared across the rows of one profile. Each block at a
positive left anchor refers to an earlier one. The integer checks include
the probability endpoints, the shared anchor and all three coefficients
of the carried upper bound. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.Poly
open Set PackedMoment PackedMoment.Lanes
open Sharp.Windows.Strip
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def Strip.quick (z : Poly.Strip) (p : Input) (s : Receipt) (m : MeshWords) :=
  decide (1 ≤ z.l ∧ z.l ≤ z.r ∧ z.r ≤ 1000 ∧ z.left < z.right ∧ z.right ≤ 4000 ∧
    z.left ≤ z.nxt ∧ z.nxt ≤ z.right ∧ z.r0 ≤ z.r1 ∧ z.h0 ≤ z.h1 ∧
    z.a < z.e ∧ z.e ≤ 4000) &&
  z.checkErrors p s &&
  (Nat.beq z.right 4000 ||
    Nat.ble (Nat.add (Nat.mul z.e (10^81/4000)) 1)
      (PackedOrder.digit (Lanes.Fast.adjusted z.l z.r (s.q z.right)) 320 0)) &&
  Poly.check z (encodedFast z.l z.r (s.q z.left)) (encodedFast z.l z.r (s.q z.right)) &&
  m.check z

theorem Strip.quick_eq (z : Poly.Strip) (p : Input) (s : Receipt) (m : MeshWords) :
    z.quick p s m = z.ok p s m := by
  simp only [Strip.quick, Strip.ok, Strip.checkAll, Strip.stopOK,
    encodedFast_eq,Lanes.Fast.adjusted_eq]

structure Table where
  n : ℕ
  cell : ℕ → Poly.Strip
  prev : ℕ → ℕ

namespace Table

def check (t : Poly.Table) (p : Input) (s : Receipt) (m : MeshWords) (i : ℕ) :=
  let z := t.cell i
  z.quick p s m &&
    (Nat.beq z.left 0 || (decide (t.prev i < i) && (t.cell (t.prev i)).after z))

def Valid (t : Poly.Table) (a : Test) := ∀ i < t.n, Complete a (t.cell i)

variable {p q : Input} {row : Row} {s : Receipt} {m : MeshWords} {t : Poly.Table}

theorem valid (h : Ready p row s) (hm : m.Valid (p.full row))
    (hc : Span (t.check p s m) 0 t.n) : t.Valid (p.full row) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have H := hc i (Nat.zero_le i) hi
    simp only [check,Strip.quick_eq,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at H
    refine h.complete hm H.1 ?_
    rcases H.2 with he|⟨hlt,ha⟩
    · exact Strip.initial _ (Nat.beq_eq.mp he)
    · exact (ih _ hlt (hlt.trans hi)).next ha

theorem reuse (he : q = {p with omega := q.omega, charge := q.charge})
    (hc : Span (t.check p s m) 0 t.n) : Span (t.check q s m) 0 t.n := by
  conv => arg 1; arg 2; rw [he]
  exact hc

end Table
end Sharp.Windows.StripDP.Poly
