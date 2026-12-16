module

public import ProphetSecretary.Proofs.Fixed.DirectRowLoss
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology
namespace Sharp.Fixed.DirectCheck
open Loss
variable {l L a A r b k x y q G s : ℝ} {f g : Fn} {c : Cells}

namespace Band
open RaisedCheck
variable {d : Band} {m : Cell} {j : Bracket}


/-! Finite mark and rate rows for the direct comparison. The four corner
tests use the time midpoints and the rank trapezoid rule in Corner.
The same nonnegative debit is used on the whole parameter rectangle.
Rounding may lower the certified line and raise the three coefficients. -/

structure Table where
  R : ℕ → ℝ
  H : ℕ → ℝ
  bracket : ℕ → Bracket
  cap : ℝ

def Table.cell (v : Table) (c : Cells) (i : ℕ) : Cell :=
  ⟨c.edge i,c.edge (i+1),0,v.R i,v.H i⟩

def Table.Valid (v : Table) (d : Band) (c : Cells) :=
  ∀ i < c.n, d.Valid (v.cell c i) ∧ (v.bracket i).Valid d.L d.A (c.edge (i+1))

structure Bin where
  I₀ : ℝ
  I₁ : ℝ
  θ : ℝ
  err : ℝ
  p : ℝ

def Bin.line (u : Bin) (x : ℝ) := u.I₀ + u.I₁*x

/-- Scalar interval estimates for the chosen rate bin. Because the
tangent is affine, testing both endpoints controls all marks. -/
def Bin.Bounds (u : Bin) (r b G k : ℝ) :=
  1/2+k/12 ≤ u.θ ∧ 1-exp (k-r) ≤ u.err ∧ success k ≤ u.p ∧
  ∃ t : Tangent, t.valid r b k ∧ Monotone (t.line r b (cap r b 0) G k false) ∧
    u.line 0 ≤ t.line r b (cap r b 0) G k false 0 ∧
    u.line 1 ≤ t.line r b (cap r b 0) G k false 1

def Bin.bound (u : Bin) (v : Table) (d : Band) (c : Cells) (i : ℕ) :=
  let m := v.cell c i
  u.θ*d.prof m (v.bracket i) - d.neg m + u.err*d.late m + d.pen m v.cap

def Bin.Test (u : Bin) (v : Table) (d : Band) (c : Cells) :=
  ∀ i < c.n, u.p * (u.bound v d c i - u.line (c.edge i)) ≤ c.loss i

private theorem interpolate {u : Bin} {t : Tangent} (hx : x ∈ unit)
    (h₀ : u.line 0 ≤ t.line r b (cap r b 0) G k false 0)
    (h₁ : u.line 1 ≤ t.line r b (cap r b 0) G k false 1) :
    u.line x ≤ t.line r b (cap r b 0) G k false x := by
  let f := t.line r b (cap r b 0) G k false
  have he : f x = (1-x)*f 0 + x*f 1 := by
    unfold f Tangent.line
    ring
  change u.line x ≤ f x
  rw [he]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hx.2))
    (mul_le_mul_of_nonneg_left h₁ hx.1))
  unfold Bin.line
  exact le_of_eq (by ring)

theorem row {v : Table} {u : Bin} (hr : r ∈ Icc d.l d.L) (hb : b ∈ Icc d.a d.A)
    (hk : k ∈ Ioc 0 r) (hH : cap r b 0 ≤ v.cap) (hv : v.Valid d c)
    (hu : u.Bounds r b G k) (ht : u.Test v d c) : Row r b G k c := by
  obtain ⟨hθ,hε,hp,t,h₁,h₂,h₃,h₄⟩ := hu
  refine ⟨t,u.bound v d c,h₁,h₂,?_⟩
  intro i hi
  constructor
  · intro x hx
    obtain ⟨hm,hj⟩ := hv i hi
    have hh := loss_le hr hb hk hH hm hj hx
    have h₀ : 0 ≤ profile d.L d.A d.a (v.cell c i).hi :=
      integral_nonneg (fun _ => mul_nonneg (ind_mem _).1 (le_max_right _ _))
    exact hh.trans (add_le_add (add_le_add (sub_le_sub
      (mul_le_mul_of_nonneg_right hθ (h₀.trans (profile_le hr hb _ hj))) le_rfl)
      (mul_le_mul_of_nonneg_right hε (le_max_right _ _))) le_rfl)
  · have hh := interpolate (c.edge_mem hi.le) h₃ h₄
    have hs : 0 ≤ success k := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hk.1.le))
    refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hh _) hs) ?_
    rcases le_total 0 (u.bound v d c i - u.line (c.edge i)) with h|h
    · exact (mul_le_mul_of_nonneg_right hp h).trans (ht i hi)
    exact (mul_nonpos_of_nonneg_of_nonpos hs h).trans (c.nonneg i hi)

/-- The only remaining interval tests concern scalar parameters, the
cap and tangent. All loss and corner tests are finite. -/
theorem finite_certify {v : Table} {bins : List Bin}
    (hr : r ∈ Icc d.l d.L) (hb : b ∈ Icc d.a d.A)
    (hc : d.Corners c q) (hH : cap r b 0 ≤ v.cap) (hv : v.Valid d c)
    (ht : ∀ u ∈ bins, u.Test v d c)
    (hu : ∀ k ∈ Ioc 0 r, ∃ u ∈ bins, u.Bounds r b G k) :
    ∃ D : Fn, Windows.steps D ∧ (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ D x) ∧
      (∀ k ∈ Ioc 0 r, ∃ t, debit r b G k D t) ∧ 0.000001 < direct r b D := by
  apply d.certify hr hb hc
  intro k hk
  obtain ⟨u,hmem,he⟩ := hu k hk
  exact row hr hb hk hH hv he (ht u hmem)

end Band
end Sharp.Fixed.DirectCheck
