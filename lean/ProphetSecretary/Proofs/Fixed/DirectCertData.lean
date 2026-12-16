module

public import ProphetSecretary.Proofs.Fixed.CertNodes
public import ProphetSecretary.Proofs.Fixed.DirectRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
open Real Set
namespace Sharp.Fixed.Cert.Direct
open IID.Middle DirectCheck


/-! Each mark cell carries its two price inversion brackets and
the rounded debit used in all four corner tests of the direct comparison. -/

structure Entry where
  node : Node
  loss : ℤ

structure Grid where
  entries : Array Entry
  width : ℤ

namespace Grid
variable (g : Grid)

def n := g.entries.size

def get (i : ℕ) : Entry :=
  g.entries[i]?.getD ⟨⟨0,0,0,0,0,0,0,0,0,0⟩,0⟩

def edge (i : ℕ) := if i = g.n then Q.scale else (g.get i).node.x
def loss (i : ℕ) := (g.get i).loss

def edgeLoss (i : ℕ) :=
  if i = 0 then g.loss i else
  if i = g.n then g.loss (i-1) else max (g.loss (i-1)) (g.loss i)

def ok : Bool :=
  g.edge 0 == 0 && (List.range g.n).all fun i =>
    decide ((g.get i).node.y = g.edge (i+1) ∧ g.edge i < g.edge (i+1) ∧
      g.edge (i+1) - g.edge i ≤ g.width ∧ 0 ≤ g.loss i)

theorem bounds (hg : g.ok = true) {i : ℕ} (hi : i < g.n) :
    (g.get i).node.y = g.edge (i+1) ∧ g.edge i < g.edge (i+1) ∧
    g.edge (i+1) - g.edge i ≤ g.width ∧ 0 ≤ g.loss i :=
  of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hg).2 i (List.mem_range.mpr hi))

noncomputable def cells (hg : g.ok = true) : Cells := by
  refine ⟨g.n,fun i => Q.val (g.edge i),fun i => Q.val (g.loss i),Q.val g.width,
    ?_,?_,fun i hi => (Q.val_lt.mpr (g.bounds hg hi).2.1).le,?_,
    fun i hi => zero_le_val (g.bounds hg hi).2.2.2⟩
  · have hh : g.edge 0 = 0 := by
      simp only [ok,Bool.and_eq_true,beq_iff_eq] at hg
      exact hg.1
    rw [hh,Q.val_zero]
  · simp [edge]
  intro i hi
  rw [← val_sub,Q.val_le]
  exact (g.bounds hg hi).2.2.1

theorem debit (hg : g.ok = true) {i : ℕ} (hi : i ≤ g.n) :
    (g.cells hg).D ((g.cells hg).edge i) ≤ Q.val (g.edgeLoss i) := by
  have hm {u v : ℕ} (hu : u < v) (hv : v ≤ g.n) :
      (g.cells hg).edge u < (g.cells hg).edge v := by
    induction v,hu using Nat.le_induction with
    | base => exact Q.val_lt.mpr (g.bounds hg hv).2.1
    | succ v _ ih =>
      exact (ih (Nat.le_of_succ_le hv)).trans (Q.val_lt.mpr (g.bounds hg hv).2.1)
  obtain ⟨j,hj,hx,he⟩ := (g.cells hg).attained ((g.cells hg).edge_mem hi)
  have hlo : j ≤ i := le_of_not_gt fun h => (hm h (Nat.le_of_lt hj)).not_ge hx.1
  have hhi : i ≤ j+1 := le_of_not_gt fun h => (hm h hi).not_ge hx.2
  rw [he]
  change Q.val (g.loss j) ≤ Q.val (g.edgeLoss i)
  rw [Q.val_le]
  change j < g.n at hj
  unfold edgeLoss
  split_ifs with h₀ h₁
  · exact le_of_eq (congrArg g.loss (by omega))
  · exact le_of_eq (congrArg g.loss (by omega))
  by_cases hh : j = i
  · rw [hh]; exact le_max_right _ _
  rw [show j = i-1 by omega]
  exact le_max_left _ _

end Grid
end Sharp.Fixed.Cert.Direct
