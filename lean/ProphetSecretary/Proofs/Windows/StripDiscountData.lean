module

public import ProphetSecretary.Proofs.Windows.StripPrefixCheck
public import ProphetSecretary.Proofs.Windows.StripZero
import Mathlib.Tactic.Linarith

/-! Rational checks for the two enclosing cut times and the denominator
in the distinguished prefix discount. All entries use the same scale. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.Strip.GridCost
open StripChord WeightsMesh StripDP Single

structure DiscountTable where
  i : ℕ
  j : ℕ
  w : ℕ → ℤ
  old : ℕ → ℤ
  c : ℤ
  D : ℤ
  upper : ℕ → ℤ
  lower : ℕ → ℤ
  mass : ℕ → ℤ

namespace DiscountTable

def scale (d : DiscountTable) : ℚ := (d.c:ℚ)/S
def denom (d : DiscountTable) : ℚ := (d.D:ℚ)/S
def leftTerm (d : DiscountTable) (p : Input) (k : ℕ) := 1/z p.d.U d.i k
def rightTerm (d : DiscountTable) (p : Input) (k : ℕ) := 1/z p.d.L d.j (k+1)
def massTerm (d : DiscountTable) (p : Input) (k : ℕ) := 1/(z p.d.U d.j k)^2

def header (d : DiscountTable) (p : Input) := decide (
  d.i ≤ d.j ∧ d.j ≤ 4000 ∧ 0 < z p.d.U d.j 0 ∧
  avg d.upper d.i ≤ star p ∧ star p ≤ avg d.lower d.j ∧
  1+q p.d.U d.i * avg d.mass d.j ≤ d.denom ∧ 0 ≤ d.scale)

def weightItem (d : DiscountTable) (p : Input) (k : ℕ) := decide (
  0 ≤ q d.w k ∧ q d.w k ≤ 1/(z p.d.L d.i (k+1))^2 ∧
  d.scale*q d.old k ≤ q p.weight k)

structure Bounds (d : DiscountTable) (p : Input) : Prop where
  ok : d.header p = true
  left : Span (upperItem (d.leftTerm p) d.upper) 0 d.i
  right : Span (lowerItem (d.rightTerm p) d.lower) 0 d.j
  mass : Span (upperItem (d.massTerm p) d.mass) 0 d.j
  weights : Span (d.weightItem p) 0 d.i

variable {p : Input} {r : Row} {d : DiscountTable}

theorem Bounds.sound (h : d.Bounds p) (ha : (p.full r).valid)
    (hc : ∀ k < 4000, DiscountGrid.point (p.full r) (scaled p.ratio) (scaled d.w)
      (scaled d.old) d.i d.j d.scale d.denom k) : Discount (p.full r) := by
  obtain ⟨hij,hj,hz,hl,hr,hd,hs⟩ := of_decide_eq_true h.ok
  have hi := hij.trans hj
  have hm : (p.full r).m = 4000 := rfl
  have hu (k : ℕ) : (p.full r).p.U ((p.full r).t k) = (q p.d.U k:ℝ) :=
    (p.right r k).trans (q_cast p.d.U k).symm
  have hw (k : ℕ) (hk : k < d.i) := of_decide_eq_true (h.weights k (Nat.zero_le _) hk)
  refine DiscountGrid.TestData.sound (i:=d.i) (j:=d.j) (c:=(d.scale:ℝ)) (D:=(d.denom:ℝ))
    (w:=scaled d.w) (old:=scaled d.old) ?_ ha (p.full_shape r).weight (p.full_shape r).ratio
  refine ⟨hij,hj,?_,?_,?_,?_,?_,?_,?_,hc⟩
  · rw [← node_zero (p.full r),z_U p r (Nat.zero_le _) hj,node_zero]
    exact_mod_cast hz
  · rw [hm,Nat.cast_ofNat,star_eq]
    refine le_trans (le_of_eq ?_) ((upper_total h.left).trans (Rat.cast_le.mpr hl))
    apply congrArg (fun x : ℝ => x/4000)
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [z_U p r (Finset.mem_range.mp hk).le hi,leftTerm]
    push_cast; rfl
  · rw [hm,Nat.cast_ofNat,star_eq]
    refine ((Rat.cast_le.mpr hr).trans (lower_total h.right)).trans_eq ?_
    apply congrArg (fun x : ℝ => x/4000)
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [z_L p r (Finset.mem_range.mp hk) hj,rightTerm]
    push_cast; rfl
  · have hh := (Rat.cast_le (K:=ℝ)).mpr hd
    rw [Rat.cast_add,Rat.cast_one,Rat.cast_mul,← hu] at hh
    have v : Grid.Valid (p.full r) := ⟨ha⟩
    have hn := v.t_unit hi
    have hp := (v.L hn).trans_le (ha.2.2.2.2.2.2.2.2.2.1 _ hn).2
    rw [hm,Nat.cast_ofNat]
    refine (add_le_add_right (mul_le_mul_of_nonneg_left
      ((le_of_eq ?_).trans (upper_total h.mass)) hp.le) _).trans hh
    apply congrArg (fun x : ℝ => x/4000)
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [z_U p r (Finset.mem_range.mp hk).le hj,massTerm]
    push_cast; rfl
  · exact_mod_cast hs
  · intro k hk
    rw [dens,z_L p r hk hi,← q_cast]
    constructor
    · exact_mod_cast (hw k hk).1
    · exact_mod_cast (hw k hk).2.1
  · intro k hk
    rw [← q_cast,← q_cast]
    exact_mod_cast (hw k hk).2.2

end DiscountTable
end Sharp.Windows.Strip.GridCost
