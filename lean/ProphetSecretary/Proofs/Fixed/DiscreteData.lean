module

public import ProphetSecretary.Proofs.Games.WindowData
public import ProphetSecretary.Proofs.Fixed.CopyData
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Fixed.Discrete
open Game PS Prices
variable {E : Normal} {x : ℝ} {i n : ℕ}

def retain (G : Game) := {G with active := {i ∈ G.active | 0 < Prices.success G i}}

def prepend (D : Law) (G : Game) : Game :=
  {G with active := insert 0 (Nat.succ '' G.active)
          law := fun i => Nat.casesOn i D G.law}

def row (E : Normal) (n : ℕ) : Normal :=
  {E with G := prepend E.D (retain (approx E n))}

@[simp] theorem row_d (E : Normal) (n : ℕ) : (row E n).d = E.d := rfl
@[simp] theorem row_law (E : Normal) (n : ℕ) (i : ℕ) :
    (row E n).G.law (i+1) = (approx E n).law i := rfl
@[simp] theorem row_D (E : Normal) (n : ℕ) : (row E n).D = E.D := rfl



theorem main_active (E : Normal) (n : ℕ) : 0 ∈ (row E n).G.active := Or.inl rfl

theorem row_finite (E : Normal) (n : ℕ) : (row E n).G.active.Finite :=
  ((show (retain (approx E n)).active.Finite from
    (Window.finite_approx E n).subset (fun _ hi => hi.1)).image Nat.succ).insert _

theorem row_bound (h : E.valid) (hn : 1 ≤ n) : (row E n).G.bounded E.G.V := by
  have hb := Approx.approx_bound h hn
  have hl (i : ℕ) (hi : i ∈ (row E n).G.active) :
      Offer ((row E n).G.law i) ∧ ∀ᵐ x ∂(row E n).G.law i, x ≤ E.G.V := by
    rcases hi with rfl|⟨j,hj,rfl⟩
    · exact (Area.bound h).2.2.1 0 (Area.active h)
    · exact hb.2.2.1 j hj.1
  refine ⟨hb.1,hb.2.1,hl,hb.2.2.2.1,hb.2.2.2.2.1,fun x _ => ?_⟩
  have hf := row_finite E n
  rw [intensity,show (row E n).G.ν = 0 from rfl,zero_add,Measure.sum_apply _ measurableSet_Ioi,
    tsum_eq_sum (s := hf.toFinset) (fun i hi => by
      rw [ite_eq_right (mt hf.mem_toFinset.mpr hi)]; simp)]
  refine ENNReal.sum_lt_top.mpr fun i hi => ?_
  have hi' := hf.mem_toFinset.mp hi
  have := (hl i hi').1.1
  rw [ite_eq_left hi']
  exact measure_lt_top _ _


end Sharp.Fixed.Discrete
