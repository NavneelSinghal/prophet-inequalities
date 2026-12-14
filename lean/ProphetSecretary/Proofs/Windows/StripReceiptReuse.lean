module

public import ProphetSecretary.Proofs.Windows.StripPrefixInteger
public import ProphetSecretary.Proofs.Windows.StripDiscountReceipt

/-! Rows of one profile may differ in their block weights and charges.
Neither enters the prefix or discount checks. Compare the inputs before
specializing the numerical tests so the kernel need not reduce the
concrete tables when checking that the results transfer to another row. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.Strip.GridCost
open StripChord

variable {p u : Input} {r : Row}

theorem prefix_receipt_reuse {t : ℤ} {s : PrefixReceipt} {v : Bracket}
    (ha : (u.full r).valid)
    (he : u = {p with omega := u.omega, charge := u.charge})
    (h : s.ok p v t = true)
    (ht : Span (s.trapItem p v) 0 v.i)
    (hr : Span (s.rectItem p v) 0 v.j)
    (hl : Span (s.lossItem p v) 0 v.i)
    (hs : Span (s.step p v) 0 v.j) :
    PrefixTest (u.full r) ((t:ℝ)/S) := by
  rw [he] at ha ⊢
  exact prefix_receipt_bound (s:=s) (v:=v) ha h ht hr hl hs

theorem prefix_integer_reuse {t : ℤ} {s : PrefixReceipt} {v : Bracket}
    (ha : (u.full r).valid)
    (he : u = {p with omega := u.omega, charge := u.charge})
    (h : s.ok p v t = true)
    (ht : Span (s.trapInt p v) 0 v.i)
    (hr : Span (s.rectInt p v) 0 v.j)
    (hl : Span (s.lossInt p v) 0 v.i)
    (hs : Span (s.step p v) 0 v.j) :
    PrefixTest (u.full r) ((t:ℝ)/S) := by
  rw [he] at ha ⊢
  exact prefix_integer_bound (s:=s) (v:=v) ha h ht hr hl hs

theorem DiscountReceipt.reuse {s : DiscountReceipt} {d : DiscountTable}
    (ha : (u.full r).valid)
    (he : u = {p with omega := u.omega, charge := u.charge})
    (h : s.Bounds d p) : Discount (u.full r) := by
  rw [he] at ha ⊢
  exact DiscountReceipt.verified (s:=s) (d:=d)
    ⟨h.ok,h.upper,h.lower,h.mass,h.weights,h.points,h.steps⟩ ha

end Sharp.Windows.Strip.GridCost
