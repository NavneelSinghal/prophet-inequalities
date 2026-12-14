module

public import ProphetSecretary.Proofs.IID.MiddleOutput
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A value and its first two derivatives with respect to the rate.
The real and interval computations use the same arithmetic expressions. -/
@[expose] public section
open Real Set
namespace Sharp.IID.Middle.Output

structure Jet (α : Type) where
  v : α
  d : α
  dd : α

structure Ops (α : Type) where
  add : α → α → α
  sub : α → α → α
  mul : α → α → α
  div : α → α → α
  neg : α → α
  ex : α → α
  ln : α → α
  zero : α
  one : α
  target : α

noncomputable def realOps : Ops ℝ :=
  ⟨(·+·),(·-·),(·*·),(·/·),(-·),exp,log,0,1,lower⟩

def boxOps : Ops Q :=
  ⟨Q.add,Q.sub,Q.mul,Q.div,Q.neg,Q.ex,Q.ln,Q.exact 0,one,target⟩

namespace Jet

variable {α : Type} (x y : Jet α) (o : Ops α)

def const (o : Ops α) (a : α) : Jet α := ⟨a,o.zero,o.zero⟩

def rate (o : Ops α) (l : α) : Jet α := ⟨l,o.one,o.zero⟩

def add : Jet α := ⟨o.add x.v y.v,o.add x.d y.d,o.add x.dd y.dd⟩
def sub : Jet α := ⟨o.sub x.v y.v,o.sub x.d y.d,o.sub x.dd y.dd⟩
def neg : Jet α := ⟨o.neg x.v,o.neg x.d,o.neg x.dd⟩

def mul : Jet α :=
  let p := o.mul x.d y.d
  ⟨o.mul x.v y.v,o.add (o.mul x.d y.v) (o.mul x.v y.d),
    o.add (o.add (o.mul x.dd y.v) p) (o.add p (o.mul x.v y.dd))⟩

def div : Jet α :=
  let v := o.div x.v y.v
  let d := o.div (o.sub x.d (o.mul v y.d)) y.v
  let q := o.mul d y.d
  ⟨v,d,o.div (o.sub (o.sub x.dd (o.add q (o.mul v y.dd))) q) y.v⟩

def ex : Jet α :=
  let v := o.ex x.v
  let d := o.mul v x.d
  ⟨v,d,o.add (o.mul d x.d) (o.mul v x.dd)⟩

def ln : Jet α :=
  let d := o.div x.d x.v
  ⟨o.ln x.v,d,o.div (o.sub x.dd (o.mul d x.d)) x.v⟩

def terminal (o : Ops α) (l : α) (T K Z : Jet α) : Jet α :=
  let L := rate o l
  let I := const o o.one
  let C := const o o.target
  let E := (L.neg o).ex o
  let M := ((L.neg o).mul (I.sub T o) o).ex o
  let X := M.add ((((C.mul L o).mul E o).div K o)) o
  (L.mul ((I.sub C o).sub (E.mul Z o) o) o).add ((K.mul M o).mul (X.ln o) o) o

end Jet

def Twice (f : ℝ → Jet ℝ) (s : ℝ) :=
  HasDerivAt (fun l => (f l).v) (f s).d s ∧ HasDerivAt (fun l => (f l).d) (f s).dd s

namespace Twice

variable {s : ℝ} {a b : ℝ → Jet ℝ}

theorem const (x : ℝ) : Twice (fun _ => Jet.const realOps x) s :=
  ⟨hasDerivAt_const _ _,hasDerivAt_const _ _⟩

theorem rate : Twice (Jet.rate realOps) s :=
  ⟨hasDerivAt_id' s,hasDerivAt_const _ _⟩

theorem add (ha : Twice a s) (hb : Twice b s) :
    Twice (fun l => (a l).add (b l) realOps) s :=
  ⟨ha.1.add hb.1,ha.2.add hb.2⟩

theorem sub (ha : Twice a s) (hb : Twice b s) :
    Twice (fun l => (a l).sub (b l) realOps) s :=
  ⟨ha.1.sub hb.1,ha.2.sub hb.2⟩

theorem neg (ha : Twice a s) : Twice (fun l => (a l).neg realOps) s := ⟨ha.1.neg,ha.2.neg⟩

theorem mul (ha : Twice a s) (hb : Twice b s) :
    Twice (fun l => (a l).mul (b l) realOps) s :=
  ⟨ha.1.mul hb.1,(ha.2.mul hb.1).add (ha.1.mul hb.2)⟩

private theorem quotient {f g : ℝ → ℝ} {u v : ℝ}
    (hf : HasDerivAt f u s) (hg : HasDerivAt g v s) (hp : g s ≠ 0) :
    HasDerivAt (fun x => f x / g x) ((u - f s/g s*v)/g s) s := by
  convert hf.div hg hp using 1
  field_simp

theorem div (ha : Twice a s) (hb : Twice b s) (hp : (b s).v ≠ 0) :
    Twice (fun l => (a l).div (b l) realOps) s := by
  have hd := quotient ha.1 hb.1 hp
  exact ⟨hd,quotient (ha.2.sub (hd.mul hb.2)) hb.1 hp⟩

theorem ex (ha : Twice a s) : Twice (fun l => (a l).ex realOps) s :=
  ⟨ha.1.exp,ha.1.exp.mul ha.2⟩

theorem ln (ha : Twice a s) (hp : (a s).v ≠ 0) :
    Twice (fun l => (a l).ln realOps) s :=
  ⟨ha.1.log hp,quotient ha.2 ha.1 hp⟩

end Twice

theorem terminal_deriv {s : ℝ} {T K Z : ℝ → Jet ℝ}
    (ht : Twice T s) (hk : Twice K s) (hz : Twice Z s)
    (hp : (K s).v ≠ 0) (hx : χ s (T s).v (K s).v ≠ 0) :
    Twice (fun l => Jet.terminal realOps l (T l) (K l) (Z l)) s := by
  have hi := Twice.const (s := s) 1
  have hc := Twice.const (s := s) lower
  have hl := Twice.rate (s := s)
  have he := hl.neg.ex
  have hm := (hl.neg.mul (hi.sub ht)).ex
  have hu := hm.add (((hc.mul hl).mul he).div hk hp)
  exact (hl.mul ((hi.sub hc).sub (he.mul hz))).add ((hk.mul hm).mul (hu.ln hx))

theorem surplus_deriv {s : ℝ} {T K Z : ℝ → Jet ℝ}
    (ht : Twice T s) (hk : Twice K s) (hz : Twice Z s)
    (hp : (K s).v ≠ 0) (hx : χ s (T s).v (K s).v ≠ 0) :
    HasDerivAt (fun l => surplus l (T l).v (K l).v (Z l).v)
      (Jet.terminal realOps s (T s) (K s) (Z s)).d s ∧
    HasDerivAt (fun l => (Jet.terminal realOps l (T l) (K l) (Z l)).d)
      (Jet.terminal realOps s (T s) (K s) (Z s)).dd s :=
  terminal_deriv ht hk hz hp hx

end Sharp.IID.Middle.Output
