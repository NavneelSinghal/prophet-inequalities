module

public import ProphetSecretary.Proofs.Windows.StripPrefixReceipt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Clear the denominators in each prefix quadrature test. The tests
check their signs before comparing the integer products. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.Strip.GridCost
open StripChord

namespace PrefixReceipt

def trapInt (s : PrefixReceipt) (_p : Input) (v : Bracket) (k : ℕ) :=
  let x := 8000*S - s.L v.i + s.L k
  let y := 8000*S - s.L v.i + s.L (k+1)
  decide (0 < x ∧ 0 < y ∧ 4000*S*S*(x+y) ≤ v.a k*x*y)

def midInt (s : PrefixReceipt) (p : Input) (j k : ℕ) :=
  32000*S - 4*(s.L j - s.L k) + 3*p.d.L k + p.d.L (k+1)

def rectInt (s : PrefixReceipt) (p : Input) (v : Bracket) (k : ℕ) :=
  let m := midInt s p v.j k
  decide (0 < m ∧ v.b k*m ≤ 32000*S*S)

def lossInt (s : PrefixReceipt) (p : Input) (v : Bracket) (k : ℕ) :=
  let m := midInt s p v.i k
  decide (0 < m ∧ v.c k*m ≤ 4*S*(2*s.W v.j - 2*s.W k - p.weight k))

private theorem scale_pos : (0:ℚ) < S := by norm_num [S]

private theorem z_eq (s : PrefixReceipt) (j k : ℕ) :
    s.zAt j k = ((8000*S - s.L j + s.L k : ℤ) : ℚ)/(8000*S) := by
  unfold zAt
  push_cast
  have hs := scale_pos
  field_simp
  ring

private theorem mid_eq (s : PrefixReceipt) (p : Input) (j k : ℕ) :
    s.midAt p j k = (s.midInt p j k : ℚ)/(32000*S) := by
  unfold midAt midInt
  push_cast
  have hs := scale_pos
  field_simp
  ring

private theorem trap_bound {x y a : ℤ}
    (h : 0 < x ∧ 0 < y ∧ 4000*S*S*(x+y) ≤ a*x*y) :
    (1/((x:ℚ)/(8000*S)) + 1/((y:ℚ)/(8000*S)))/2 ≤ (a:ℚ)/S := by
  have hs := scale_pos
  have hx : (0:ℚ) < x := by exact_mod_cast h.1
  have hy : (0:ℚ) < y := by exact_mod_cast h.2.1
  have ht : 4000*(S:ℚ)*S*(x+y) ≤ (a:ℚ)*x*y := by exact_mod_cast h.2.2
  field_simp
  linarith only [ht]

private theorem rect_bound {m b : ℤ} (h : 0 < m ∧ b*m ≤ 32000*S*S) :
    (b:ℚ)/S ≤ 1/((m:ℚ)/(32000*S)) := by
  have hs := scale_pos
  have hm : (0:ℚ) < m := by exact_mod_cast h.1
  have ht : (b:ℚ)*m ≤ 32000*S*S := by exact_mod_cast h.2
  field_simp
  linarith only [ht]

private theorem loss_bound {m c u v w : ℤ} (h : 0 < m ∧ c*m ≤ 4*S*(2*u - 2*v - w)) :
    (c:ℚ)/S ≤ ((u:ℚ)/(4000*S) - ((2*v+w : ℤ) : ℚ)/(8000*S))/((m:ℚ)/(32000*S)) := by
  have hs := scale_pos
  have hm : (0:ℚ) < m := by exact_mod_cast h.1
  have ht : (c:ℚ)*m ≤ 4*S*(2*(u:ℚ) - 2*v - w) := by exact_mod_cast h.2
  push_cast
  field_simp
  linarith only [ht]

end PrefixReceipt

theorem prefix_integer_bound {p : Input} {r : Row} {t : ℤ} {v : Bracket} {s : PrefixReceipt}
    (ha : (p.full r).valid) (h : s.ok p v t = true)
    (ht : Span (s.trapInt p v) 0 v.i)
    (hr : Span (s.rectInt p v) 0 v.j)
    (hl : Span (s.lossInt p v) 0 v.i)
    (hs : Span (s.step p v) 0 v.j) :
    PrefixTest (p.full r) ((t:ℝ)/S) := by
  refine prefix_receipt_bound ha h ?_ ?_ ?_ hs
  · intro k hk hu
    apply decide_eq_true
    rw [PrefixReceipt.z_eq,PrefixReceipt.z_eq]
    exact PrefixReceipt.trap_bound (of_decide_eq_true (ht k hk hu))
  · intro k hk hu
    apply decide_eq_true
    rw [PrefixReceipt.mid_eq]
    exact PrefixReceipt.rect_bound (of_decide_eq_true (hr k hk hu))
  · intro k hk hu
    apply decide_eq_true
    rw [PrefixReceipt.mid_eq]
    exact PrefixReceipt.loss_bound (of_decide_eq_true (hl k hk hu))

end Sharp.Windows.Strip.GridCost
