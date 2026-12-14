module

public import ProphetSecretary.Proofs.IID.MiddleExpr
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Forward differentiation of a field in the state variables.
The first block is the original state and the second block is its derivative
with respect to a parameter. Time is fixed during this differentiation. -/

@[expose] public section
open Real Set
namespace Sharp.IID.Middle.Expr
variable {n : ℕ}

def primal {α : Type*} (z : Fin (n+n) → α) (i : Fin n) := z (i.castAdd n)
def tangent {α : Type*} (z : Fin (n+n) → α) (i : Fin n) := z (Fin.natAdd n i)

@[simp] theorem primal_append {α : Type*} (u v : Fin n → α) :
    primal (Fin.append u v) = u := funext (Fin.append_left u v)
@[simp] theorem tangent_append {α : Type*} (u v : Fin n → α) :
    tangent (Fin.append u v) = v := funext (Fin.append_right u v)

def embed : Expr n → Expr (n+n)
  | .num c => num c
  | .time => time
  | .state i => state (i.castAdd n)
  | .add a b => add a.embed b.embed
  | .neg a => neg a.embed
  | .mul a b => mul a.embed b.embed
  | .div a b => div a.embed b.embed
  | .ex a => ex a.embed

def diff : Expr n → Expr (n+n)
  | .num _ | .time => num 0
  | .state i => state (Fin.natAdd n i)
  | .add a b => add a.diff b.diff
  | .neg a => neg a.diff
  | .mul a b => add (mul a.diff b.embed) (mul a.embed b.diff)
  | .div a b => div (add a.diff (neg (mul (div a.embed b.embed) b.diff))) b.embed
  | .ex a => mul (ex a.embed) a.diff

def augment (F : Fin n → Expr n) : Fin (n+n) → Expr (n+n) :=
  Fin.append (fun i => (F i).embed) (fun i => (F i).diff)

variable {t : ℝ} {z : Fin (n+n) → ℝ} {e : Expr n} {F : Fin n → Expr n}

@[simp] theorem eval_embed (t : ℝ) (z : Fin (n+n) → ℝ) (e : Expr n) :
    eval t z e.embed = eval t (primal z) e := by
  induction e <;> simp [eval,embed,primal, *]

@[simp] theorem regular_embed (t : ℝ) (z : Fin (n+n) → ℝ) (e : Expr n) :
    regular t z e.embed ↔ regular t (primal z) e := by
  induction e <;> simp [regular,embed, *]

theorem regular_diff (h : regular t (primal z) e) : regular t z e.diff := by
  induction e with
  | num | time | state => trivial
  | add a b ia ib => exact ⟨ia h.1,ib h.2⟩
  | neg a ia => exact ia h
  | mul a b ia ib => exact ⟨⟨ia h.1,(regular_embed ..).mpr h.2⟩,
      ⟨(regular_embed ..).mpr h.1,ib h.2⟩⟩
  | div a b ia ib =>
    rw [regular] at h
    have hp : 0 < eval t z b.embed := by rw [eval_embed]; exact h.2.2
    have hb := (regular_embed t z b).mpr h.2.1
    exact ⟨⟨ia h.1,⟨⟨(regular_embed ..).mpr h.1,hb,hp⟩,ib h.2.1⟩⟩,hb,hp⟩
  | ex a ia => exact ⟨(regular_embed ..).mpr h,ia h⟩

theorem regular_augment :
    (∀ i, regular t z (augment F i)) ↔ ∀ i, regular t (primal z) (F i) := by
  constructor
  · intro h i
    simpa [augment] using h (i.castAdd n)
  · intro h i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [augment] using h j
    · simpa only [augment,Fin.append_right] using regular_diff (h j)

theorem project {I : Set ℝ} {w : ℝ → Fin (n+n) → ℝ}
    (hw : ∀ t ∈ I, HasDerivWithinAt w (fun i => eval t (w t) (augment F i)) I t) :
    ∀ t ∈ I, HasDerivWithinAt (fun s => primal (w s))
      (fun i => eval t (primal (w t)) (F i)) I t := by
  intro t ht
  refine hasDerivWithinAt_pi.mpr fun i => ?_
  simpa only [primal,augment,Fin.append_left,eval_embed] using
    hasDerivWithinAt_pi.mp (hw t ht) (i.castAdd n)

end Sharp.IID.Middle.Expr
