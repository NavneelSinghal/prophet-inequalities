module

public import ProphetSecretary.Windows
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Initial window polygons, WINDOW_METHOD.md §1. The hypotheses here
are the real comparisons in Node.check_shape of tools/window_initial.py.
Only the values and derivatives on [y,1] concern the shape tests. -/

@[expose] public section
noncomputable section
open Real Set
namespace Sharp.Windows.Strip.Potential

def p (y k : ℝ) := 1-y/k

def quad (y k H A r : ℝ) := H + p y k*(r-k) + A*(r-k)^2/2

def tail (y k H r : ℝ) := H+r-k-y*log (r/k)

def P (y k H A r : ℝ) :=
  if r < y then 0 else if r ≤ k then quad y k H A r else tail y k H r

def slope (y k A r : ℝ) :=
  if r ≤ k then p y k + A*(r-k) else 1-y/r

def difference (y M c k A r : ℝ) :=
  (p y k + A*((r+y)/2-k))*(r+c*(r-y)) - (1-M)*(r-y)

def vertex (y M c k A : ℝ) :=
  ((1-M)+A*c*y/2-(p y k+A*(y/2-k))*(1+c))/(A*(1+c))

def tailTest (y b c k A r : ℝ) : Prop :=
  r*(r+c*(r-y))*max A (y/(r*k)) ≤ 2*y*(b*r-c)

structure Shape (y b M k H A : ℝ) : Prop where
  y_pos : 0 < y
  b_pos : 0 < b
  b_le : b ≤ 1
  M_pos : 0 < M
  M_lt : M < 1
  c_nn : 0 ≤ b*y-M
  yk : y < k
  k_le : k ≤ 1
  A_nn : 0 ≤ A
  A_le : A ≤ y/k^2
  start : 0 ≤ quad y k H A y
  left : 0 ≤ difference y M (b*y-M) k A y
  right : 0 ≤ difference y M (b*y-M) k A k
  middle : 0 < A → vertex y M (b*y-M) k A ∈ Ioo y k →
    0 ≤ difference y M (b*y-M) k A (vertex y M (b*y-M) k A)
  late : k < 1 → tailTest y b (b*y-M) k A k ∧ tailTest y b (b*y-M) k A 1

variable {y b M k H A r : ℝ}

theorem P_quad (hy : y ≤ r) (hk : r ≤ k) : P y k H A r = quad y k H A r := by
  simp [P,hy.not_gt,hk]

theorem P_tail (hy : y ≤ k) (hk : 0 < k) (hr : k ≤ r) : P y k H A r = tail y k H r := by
  rcases hr.eq_or_lt with rfl|hlt
  · rw [P_quad hy le_rfl]
    simp [quad,tail,div_self hk.ne']
  · simp [P,(hy.trans hr).not_gt,hlt.not_ge]

namespace Shape
variable (hs : Shape y b M k H A)
include hs

theorem k_pos : 0 < k := hs.y_pos.trans hs.yk

theorem deriv (hr : y ≤ r) :
    HasDerivWithinAt (P y k H A) (slope y k A r) (Ici y) r := by
  have hd := hasDerivAt_id' r
  have hq : HasDerivAt (quad y k H A) (p y k + A*(r-k)) r := by
    have d := hd.sub_const k
    convert ((d.const_mul (p y k)).const_add H).add
      (((d.pow 2).const_mul A).div_const 2) using 1
    · rfl
    norm_num
    ring
  have ht : HasDerivAt (tail y k H) (1-y/r) r := by
    have hp := hs.y_pos.trans_le hr
    have hk := hs.k_pos
    convert ((hd.const_add H).sub_const k).sub
      (((hd.div_const k).log (div_pos hp hk).ne').const_mul y) using 1
    · rfl
    field_simp
  have hq' (hl : r ≤ k) :
      HasDerivWithinAt (P y k H A) (slope y k A r) (Icc y k) r := by
    rw [slope,ite_eq_left hl]
    exact hq.hasDerivWithinAt.congr_of_mem (fun _ hx => P_quad hx.1 hx.2) ⟨hr,hl⟩
  have ht' (hl : k ≤ r) :
      HasDerivWithinAt (P y k H A) (slope y k A r) (Ici k) r := by
    have he : slope y k A r = 1-y/r := by
      rcases hl.eq_or_lt with rfl|hlt
      · simp [slope,p]
      · simp [slope,hlt.not_ge]
    rw [he]
    exact ht.hasDerivWithinAt.congr_of_mem (fun _ hx => P_tail hs.yk.le hs.k_pos hx) hl
  rcases lt_trichotomy r k with hl|rfl|hl
  · exact (hq' hl.le).mono_of_mem_nhdsWithin 
      (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hl)))
  · rw [← Icc_union_Ici_eq_Ici hs.yk.le]
    exact (hq' le_rfl).union (ht' le_rfl)
  · exact (ht' hl.le).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hl))

end Shape
end Sharp.Windows.Strip.Potential
