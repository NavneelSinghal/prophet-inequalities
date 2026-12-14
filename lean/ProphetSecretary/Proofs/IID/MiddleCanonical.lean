module

public import ProphetSecretary.Proofs.IID.MiddleOutput
public import ProphetSecretary.Proofs.IID.MiddleRegular
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.FinCases

/-! The terminal surplus is independent of the particular enclosure or
subdivision that produces the two normalized arcs. Only regularity along
the solution graphs is needed for uniqueness. -/

@[expose] public section
noncomputable section
open Real Set Filter
open scoped NNReal ContDiff Topology

namespace Sharp.IID.Middle
namespace Fields
open Expr

private theorem horner_regular {n : ℕ} (t : ℝ) (x : Fin n → ℝ) (cs : List ℤ) :
    regular t x (shape cs) ∧ regular t x (slope cs) := by
  induction cs with
  | nil => simp [shape,slope,regular]
  | cons c cs ih => simp [shape,slope,regular,z,sub,two,one,ih.1,ih.2]

private theorem speed_regular {n : ℕ} (t : ℝ) (x : Fin n → ℝ) :
    regular t x speed ∧ regular t x early := by
  obtain ⟨hs,hd⟩ := horner_regular t x shapeInt
  simp [speed,early,regular,hs,hd,sub,w,one,two]

theorem first_regular (t : ℝ) (x : Fin 4 → ℝ)
    (ht : 0 < 1-x 1) (hk : 0 < x 2) (i : Fin 4) : regular t x (first i) := by
  fin_cases i <;> simp [first,regular,sub,one,eval,Q.val_scale,← sub_eq_add_neg,ht,hk]

theorem second_regular (t : ℝ) (x : Fin 7 → ℝ)
    (ht : 0 < 1-x 1) (hk : 0 < x 2) (i : Fin 7) : regular t x (second i) := by
  obtain ⟨hs,he⟩ := speed_regular t x
  have hc : 0 < Q.val cInt := by rw [cInt_val]; norm_num [lower]
  fin_cases i <;> simp [second,regular,sub,one,eval,Q.val_scale,← sub_eq_add_neg,ht,hk,hs,he,hc]

variable {n : ℕ} {F : Fin n → Expr n} {u v : ℝ → Fin n → ℝ}

private theorem right_deriv (hu : Solves F u) (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
    HasDerivWithinAt u (fun i => eval t (u t) (F i)) (Ici t) t :=
  (hu t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
    (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc ht.1 le_rfl))

theorem Solves.unique (hu : Solves F u) (hv : Solves F v)
    (hru : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, regular t (u t) (F i))
    (hrv : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, regular t (v t) (F i))
    (h₀ : u 0 = v 0) : EqOn u v (Icc 0 1) := by
  let f := fun t (x : Fin n → ℝ) i => eval t x (F i)
  let S := (fun t => (t,u t)) '' Icc (0:ℝ) 1 ∪ (fun t => (t,v t)) '' Icc (0:ℝ) 1
  have cu : ContinuousOn u (Icc 0 1) := fun t ht => (hu t ht).continuousWithinAt
  have cv : ContinuousOn v (Icc 0 1) := fun t ht => (hv t ht).continuousWithinAt
  have hc : IsCompact S :=
    (isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk cu)).union
      (isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk cv))
  have hs : LocallyLipschitzOn S (Function.uncurry f) := by
    intro z hz
    have hr : ∀ i, regular z.1 z.2 (F i) := by
      rcases hz with ⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩
      · exact hru t ht
      · exact hrv t ht
    have hd : ContDiffAt ℝ ∞ (Function.uncurry f) z :=
      contDiffAt_pi.mpr fun i => smooth_at (hr i)
    obtain ⟨K,U,hU,hK⟩ := (hd.of_le (show 1 ≤ ∞ by simp)).exists_lipschitzOnWith
    exact ⟨K,U,mem_nhdsWithin_of_mem_nhds hU,hK⟩
  obtain ⟨K,hK⟩ := hs.exists_lipschitzOnWith_of_compact hc
  let D := fun t => {x | (t,x) ∈ S}
  have hl (t) (_ : t ∈ Ico (0:ℝ) 1) : LipschitzOnWith K (f t) (D t) := by
    intro x hx y hy
    have h := hK (show (t,x) ∈ S from hx) (show (t,y) ∈ S from hy)
    rw [Prod.edist_eq, edist_self, zero_sup] at h
    exact h
  exact ODE_solution_unique_of_mem_Icc_right hl cu (right_deriv hu)
    (fun t ht => Or.inl ⟨t,Ico_subset_Icc_self ht,rfl⟩) cv (right_deriv hv)
    (fun t ht => Or.inr ⟨t,Ico_subset_Icc_self ht,rfl⟩) h₀

end Fields

structure PairSol (l : ℝ) (x : ℝ → Fin 4 → ℝ) (y : ℝ → Fin 7 → ℝ) : Prop where
  first : Fields.Solves Fields.first x
  second : Fields.Solves Fields.second y
  start : x 0 = ![l,0,1,0]
  join : y 0 = ![l,x 1 1,x 1 2,x 1 3,0,1,0]
  first_range : ∀ t ∈ Icc (0:ℝ) 1, x t 1 < 1 ∧ 0 < x t 2
  second_range : ∀ t ∈ Icc (0:ℝ) 1, y t 1 < 1 ∧ 0 < y t 2 ∧ y t 6 ≤ 0.5

/-- On rates admitting a pair of regular solutions this set is a singleton. -/
def canonical (l : ℝ) : ℝ :=
  sInf {z | ∃ x y, PairSol l x y ∧ z = surplus l (y 1 1) (y 1 2) (y 1 3)}

namespace PairSol
variable {l : ℝ} {x x' : ℝ → Fin 4 → ℝ} {y y' : ℝ → Fin 7 → ℝ}

theorem unique (h : PairSol l x y) (h' : PairSol l x' y') :
    EqOn x x' (Icc 0 1) ∧ EqOn y y' (Icc 0 1) := by
  have hx := h.first.unique h'.first
    (fun t ht => Fields.first_regular t _ (sub_pos.mpr (h.first_range t ht).1)
      (h.first_range t ht).2)
    (fun t ht => Fields.first_regular t _ (sub_pos.mpr (h'.first_range t ht).1)
      (h'.first_range t ht).2)
    (h.start.trans h'.start.symm)
  refine ⟨hx,h.second.unique h'.second
    (fun t ht => Fields.second_regular t _ (sub_pos.mpr (h.second_range t ht).1)
      (h.second_range t ht).2.1)
    (fun t ht => Fields.second_regular t _ (sub_pos.mpr (h'.second_range t ht).1)
      (h'.second_range t ht).2.1) ?_⟩
  rw [h.join, h'.join, hx (right_mem_Icc.mpr zero_le_one)]

theorem eq (h : PairSol l x y) : canonical l = surplus l (y 1 1) (y 1 2) (y 1 3) := by
  unfold canonical
  refine Eq.trans (congrArg sInf ?_) (csInf_singleton _)
  ext z
  constructor
  · rintro ⟨x',y',h',rfl⟩
    rw [(h'.unique h).2 (right_mem_Icc.mpr zero_le_one)]
    exact mem_singleton _
  · rintro rfl
    exact ⟨x,y,h,rfl⟩

end PairSol
end Sharp.IID.Middle
