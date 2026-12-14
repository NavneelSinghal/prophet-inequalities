module

public import ProphetSecretary.Proofs.IID.MiddleCellInputData
public import ProphetSecretary.Proofs.IID.MiddleAugment
public import ProphetSecretary.Proofs.IID.MiddleModel
import Mathlib.Tactic.FinCases

/-! Initial data, transfer across a normalized arc, and matching conditions
for the two levels of parameter differentiation. -/

@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace Sharp.IID.Middle.Cell
open Expr Model

variable {s : ℝ} {n : ℕ}

private theorem d_start (s : ℝ) : HasDerivAt start dStart s := by
  refine hasDerivAt_pi.mpr fun i => ?_
  fin_cases i
  · exact hasDerivAt_id' _
  · exact hasDerivAt_const _ 0
  · exact hasDerivAt_const _ 1
  · exact hasDerivAt_const _ 0

private theorem d_join {x : ℝ → Vec 4} {v : Vec 4} (h : HasDerivAt x v s) :
    HasDerivAt (fun l => join l (x l)) (dJoin 1 v) s := by
  refine hasDerivAt_pi.mpr fun i => ?_
  fin_cases i
  · exact hasDerivAt_id' _
  · exact hasDerivAt_pi.mp h 1
  · exact hasDerivAt_pi.mp h 2
  · exact hasDerivAt_pi.mp h 3
  · exact hasDerivAt_const _ 0
  · exact hasDerivAt_const _ 1
  · exact hasDerivAt_const _ 0

private theorem d_djoin {x : ℝ → Vec 4} {v : Vec 4} (h : HasDerivAt x v s) :
    HasDerivAt (fun l => dJoin 1 (x l)) (dJoin 0 v) s := by
  refine hasDerivAt_pi.mpr fun i => ?_
  fin_cases i
  · exact hasDerivAt_const _ 1
  · exact hasDerivAt_pi.mp h 1
  · exact hasDerivAt_pi.mp h 2
  · exact hasDerivAt_pi.mp h 3
  · exact hasDerivAt_const _ 0
  · exact hasDerivAt_const _ 0
  · exact hasDerivAt_const _ 0

private theorem d_append {x y : ℝ → Vec n} {u v : Vec n}
    (hx : HasDerivAt x u s) (hy : HasDerivAt y v s) :
    HasDerivAt (fun l => Fin.append (x l) (y l)) (Fin.append u v) s := by
  refine hasDerivAt_pi.mpr fun i => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using hasDerivAt_pi.mp hx j
  · simpa only [Fin.append_right] using hasDerivAt_pi.mp hy j

private theorem d_start1 (s : ℝ) :
    HasDerivAt start1 (Fin.append dStart (0 : Vec 4)) s :=
  d_append (d_start s) (hasDerivAt_const _ dStart)

private theorem d_join1 {x : ℝ → Vec 8} {v : Vec 8} (h : HasDerivAt x v s) :
    HasDerivAt (fun l => join1 l (x l))
      (Fin.append (dJoin 1 (primal v)) (dJoin 0 (tangent v))) s := by
  have hp : HasDerivAt (fun l => primal (n := 4) (x l)) (primal v) s :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mp h (i.castAdd 4)
  have ht : HasDerivAt (fun l => tangent (n := 4) (x l)) (tangent v) s :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mp h (Fin.natAdd 4 i)
  exact d_append (d_join hp) (d_djoin ht)

theorem arc {F : Field n} {X : Box (n+n)} {x : ℝ → ℝ → Vec (n+n)}
    (hr : ∀ t : ℝ, ∀ u, Mem X u → ∀ i, regular t (primal u) (F i))
    (hf : ∀ᶠ l in 𝓝 s, Fields.Solves (augment F) (x l) ∧
      ∀ t ∈ Icc (0:ℝ) 1, Mem X (x l t))
    (hd : HasDerivAt (fun l => primal (x l 0)) (tangent (x s 0)) s) :
    HasDerivAt (fun l => primal (x l 1)) (tangent (x s 1)) s := by
  refine sensitivity_augmented (F := F) (z := x) (S := Icc (Model.lower X) (Model.upper X))
    zero_le_one isCompact_Icc (convex_Icc ..) ?_ ?_ hd
  · exact fun t _ u hu => regular_augment.mpr (hr t u (mem_iff.mpr hu))
  · filter_upwards [hf] with l hl t ht
    exact ⟨mem_iff.mp (hl.2 t ht),hl.1 t ht⟩

theorem single_arcs {U : Box 8} {V : Box 14} {x : ℝ → ℝ → Vec 8} {y : ℝ → ℝ → Vec 14}
    (hu : ∀ x, Mem U x → x 1 < 1 ∧ 0 < x 2)
    (hv : ∀ y, Mem V y → y 1 < 1 ∧ 0 < y 2)
    (hf : ∀ᶠ l in 𝓝 s, SinglePair l (x l) (y l) ∧
      (∀ t ∈ Icc (0:ℝ) 1, Mem U (x l t)) ∧ ∀ t ∈ Icc (0:ℝ) 1, Mem V (y l t)) :
    HasDerivAt (fun l => primal (n := 7) (y l 1)) (tangent (y s 1)) s := by
  have h₀ := hf.self_of_nhds.1
  have h₁ : HasDerivAt (fun l => primal (n := 4) (x l 1)) (tangent (x s 1)) s := by
    refine arc (F := Fields.first) (X := U) (x := x) ?_
      (hf.mono fun _ h => ⟨h.1.first,h.2.1⟩) ?_
    · exact fun t u h => Fields.first_regular t _ (sub_pos.mpr (hu u h).1) (hu u h).2
    · rw [h₀.start,start1,tangent_append]
      exact (d_start s).congr_of_eventuallyEq
        (hf.mono fun l h => by simp only [h.1.start,start1,primal_append])
  refine arc (F := Fields.second) (X := V) (x := y) ?_
    (hf.mono fun _ h => ⟨h.1.second,h.2.2⟩) ?_
  · exact fun t u h => Fields.second_regular t _ (sub_pos.mpr (hv u h).1) (hv u h).2
  · rw [h₀.join,join1,tangent_append]
    exact (d_join h₁).congr_of_eventuallyEq
      (hf.mono fun l h => by simp only [h.1.join,join1,primal_append])

theorem double_arcs {U : Box 16} {V : Box 28} {x : ℝ → ℝ → Vec 16} {y : ℝ → ℝ → Vec 28}
    (hu : ∀ x, Mem U x → x 1 < 1 ∧ 0 < x 2)
    (hv : ∀ y, Mem V y → y 1 < 1 ∧ 0 < y 2)
    (hf : ∀ᶠ l in 𝓝 s, DoublePair l (x l) (y l) ∧
      (∀ t ∈ Icc (0:ℝ) 1, Mem U (x l t)) ∧ ∀ t ∈ Icc (0:ℝ) 1, Mem V (y l t)) :
    HasDerivAt (fun l => primal (n := 14) (y l 1)) (tangent (y s 1)) s := by
  have h₀ := hf.self_of_nhds.1
  have h₁ : HasDerivAt (fun l => primal (n := 8) (x l 1)) (tangent (x s 1)) s := by
    refine arc (F := augment Fields.first) (X := U) (x := x) ?_
      (hf.mono fun _ h => ⟨h.1.first,h.2.1⟩) ?_
    · exact fun t u h => regular_augment.mpr
        (Fields.first_regular t _ (sub_pos.mpr (hu u h).1) (hu u h).2)
    · rw [h₀.start,start2,tangent_append]
      exact (d_start1 s).congr_of_eventuallyEq
        (hf.mono fun l h => by simp only [h.1.start,start2,primal_append])
  refine arc (F := augment Fields.second) (X := V) (x := y) ?_
    (hf.mono fun _ h => ⟨h.1.second,h.2.2⟩) ?_
  · exact fun t u h => regular_augment.mpr
      (Fields.second_regular t _ (sub_pos.mpr (hv u h).1) (hv u h).2)
  · rw [h₀.join,join2,tangent_append]
    exact (d_join1 h₁).congr_of_eventuallyEq
      (hf.mono fun l h => by simp only [h.1.join,join2,primal_append])

end Sharp.IID.Middle.Cell
