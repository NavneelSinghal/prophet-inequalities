module

public import ProphetSecretary.Proofs.IID.MiddleCellInputData
public import ProphetSecretary.Proofs.IID.MiddlePoint
import Mathlib.Tactic.FinCases

/-! Initial boxes for the augmented systems and their projections to
the state coordinates. Rates are carried along the entire closed cell. -/
@[expose] public section
open Real Set
namespace Sharp.IID.Middle.Cell
open Expr Model

variable {n : ℕ} {l : ℝ} {L : Q}

def initD : Box 4 := ![Output.one,Q.exact 0,Q.exact 0,Q.exact 0]
def nextD (d : Q) (X : Box 4) : Box 7 :=
  ![d,X 1,X 2,X 3,Q.exact 0,Q.exact 0,Q.exact 0]

def init1 (L : Q) : Box 8 := Fin.append (startFirst L) initD
def init2 (L : Q) : Box 16 :=
  Fin.append (init1 L) (Fin.append initD (fun _ : Fin 4 => Q.exact 0))
def next1 (L : Q) (X : Box 8) : Box 14 :=
  Fin.append (startSecond L (primal X)) (nextD Output.one (tangent X))
def next2 (L : Q) (X : Box 16) : Box 28 :=
  Fin.append (next1 L (primal X))
    (Fin.append (nextD Output.one (primal (tangent (n := 8) X)))
      (nextD (Q.exact 0) (tangent (tangent (n := 8) X))))

def ok1 (L : Q) (U X : Box 8) (V Y : Box 14) :=
  pointOK L (primal U) (primal X) (primal V) (primal Y)

def ok2 (L : Q) (U X : Box 16) (V Y : Box 28) :=
  ok1 L (primal U) (primal X) (primal V) (primal Y)

theorem mem_append {X Y : Box n} {x y : Vec n} (hx : Mem X x) (hy : Mem Y y) :
    Mem (Fin.append X Y) (Fin.append x y) := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using hx j
  · simpa only [Fin.append_right] using hy j

theorem mem_primal {X : Box (n+n)} {x : Vec (n+n)} (hx : Mem X x) :
    Mem (primal X) (primal x) := fun i => hx (i.castAdd n)

theorem mem_tangent {X : Box (n+n)} {x : Vec (n+n)} (hx : Mem X x) :
    Mem (tangent X) (tangent x) := fun i => hx (Fin.natAdd n i)

private theorem zero_mem : (Q.exact 0).Holds 0 := by simpa using Q.exact_holds 0

private theorem initD_mem : Mem initD dStart := by
  intro i
  fin_cases i
  · exact Output.one_holds
  all_goals exact zero_mem

private theorem nextD_mem {X : Box 4} {x : Vec 4} {d : Q} {u : ℝ} (hd : d.Holds u)
    (hx : Mem X x) : Mem (nextD d X) (dJoin u x) := by
  intro i
  fin_cases i
  · exact hd
  · exact hx 1
  · exact hx 2
  · exact hx 3
  all_goals exact zero_mem

theorem init1_mem (hL : L.Holds l) : Mem (init1 L) (start1 l) :=
  mem_append (mem_startFirst hL) initD_mem

theorem init2_mem (hL : L.Holds l) : Mem (init2 L) (start2 l) :=
  mem_append (init1_mem hL) (mem_append initD_mem (fun _ => zero_mem))

theorem next1_mem {X : Box 8} {x : Vec 8} (hL : L.Holds l) (hx : Mem X x) :
    Mem (next1 L X) (join1 l x) :=
  mem_append (mem_startSecond hL (mem_primal (n := 4) hx))
    (nextD_mem Output.one_holds (mem_tangent (n := 4) hx))

theorem next2_mem {X : Box 16} {x : Vec 16} (hL : L.Holds l) (hx : Mem X x) :
    Mem (next2 L X) (join2 l x) :=
  mem_append (next1_mem hL (mem_primal (n := 8) hx))
    (mem_append (nextD_mem Output.one_holds (mem_primal (n := 4) (mem_tangent (n := 8) hx)))
      (nextD_mem zero_mem (mem_tangent (n := 4) (mem_tangent (n := 8) hx))))

theorem single_ranges {U X : Box 8} {V Y : Box 14} (hok : ok1 L U X V Y = true) :
    (∀ x, Mem U x → x 1 < 1 ∧ 0 < x 2) ∧ ∀ y, Mem V y → y 1 < 1 ∧ 0 < y 2 := by
  unfold ok1 at hok
  refine ⟨fun x hx => point_first_range hok (mem_primal (n := 4) hx),fun y hy => ?_⟩
  have he := point_second_range hok (mem_primal (n := 7) hy)
  exact ⟨he.1,he.2.1⟩

theorem double_ranges {U X : Box 16} {V Y : Box 28} (hok : ok2 L U X V Y = true) :
    (∀ x, Mem U x → x 1 < 1 ∧ 0 < x 2) ∧ ∀ y, Mem V y → y 1 < 1 ∧ 0 < y 2 := by
  unfold ok2 at hok
  obtain ⟨hu,hv⟩ := single_ranges hok
  exact ⟨fun x hx => hu _ (mem_primal (n := 8) hx),fun y hy => hv _ (mem_primal (n := 14) hy)⟩

end Sharp.IID.Middle.Cell
