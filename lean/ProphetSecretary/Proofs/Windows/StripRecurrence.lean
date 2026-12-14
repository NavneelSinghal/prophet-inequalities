module

public import ProphetSecretary.Proofs.Windows.StripVertical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! From strip controls to Test.dp.

For each used cell one supplies its time and probability coordinates, the
affine charge majorant, the debit minorant and the recurrence controls.
The same controls can serve the entire rectangle. The implications here
do not assume that the endpoint inequalities hold at interior grid points.
The forced prefix needs only one total charge. -/

@[expose] public section
noncomputable section
open Set
namespace Sharp.Windows.StripDP

/-- At a knot use the four scalar block inequalities directly. In the
interior use the inequalities for the three bounding controls instead. -/
inductive Checked (s B : ℝ) : ℝ → Column → Fee → Prop where
  | knot {x p c} (h : Check s B x p c) : Checked s B x p c
  | inside {x y z u w p q r h c d e}
      (hp : Check s B x p c) (hq : Check s B y q d) (hr : Check s B z r e)
      (hu : u ∈ Icc (0:ℝ) 1) (hm : Spatial x y z u w p q r h) :
      Checked s B w h (Fee.blend u c d e)

theorem Checked.check {s B w : ℝ} {p : Column} {c : Fee} (h : Checked s B w p c) :
    Check s B w p c := by
  cases h with
  | knot h => exact h
  | inside hp hq hr hu hm => exact hp.interpolate hq hr hu hm

variable {a : Test} {A F : Table} {D : Bool} {i j k : ℕ} {bound : ℝ}

def point (a : Test) (A F : Table) (i j : ℕ) : Point :=
  ⟨A i j,a.earlier i * F i j⟩

/-- A direct step between two grid neighbours, an interval interpolated
from three controls, or the constant extension of the potential at fixed
incoming mean above a cap. -/
inductive Across (a : Test) (A F : Table) (i j : ℕ) : Prop where
  | step {l h t : ℝ} {p q : Column}
      (ht : t ∈ Icc (0:ℝ) 1) (hb : a.earlier i = line t h l)
      (hc : TimeCheck false l h t (a.u j) (a.u (j+1)) p q)
      (hp : point a A F i j = p.eval (a.earlier i) t)
      (hq : point a A F i (j+1) = q.eval (a.earlier i) t) :
      Across a A F i j
  | strip {l h t x y z u v : ℝ} {p q r c d : Column}
      (ht : t ∈ Icc (0:ℝ) 1) (hb : a.earlier i = line t h l)
      (hp : TimeCheck true l h t x y p q) (hq : TimeCheck true l h t y z q r)
      (hm : y = (x+z)/2) (hx : x ≤ z) (hz : z ≤ 1)
      (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (huv : u ≤ v)
      (hc : Spatial x y z u (a.u j) p q r c) (hd : Spatial x y z v (a.u (j+1)) p q r d)
      (hs : point a A F i j = c.eval (a.earlier i) t)
      (hw : point a A F i (j+1) = d.eval (a.earlier i) t) :
      Across a A F i j
  | above (ha : A i (j+1) = A i j - (a.u (j+1)-a.u j)*a.earlier i*F i j)
      (hf : F i (j+1) = F i j) : Across a A F i j

theorem Across.horizontal (h : Across a A F i j) (hj : j < a.n) : Horizontal a A F i j := by
  have hh : Next (a.u j) (a.u (j+1)) (point a A F i j) (point a A F i (j+1)) := by
    cases h with
    | step ht hb hc hp hq =>
      rw [hp,hq]
      exact (hc.compare ht hb).1
    | strip ht hb hp hq hm hx hz hu hv huv hc hd hs hw =>
      have hj' : a.u j < 1 := by
        have hn : (0:ℝ) < a.n := by exact_mod_cast (Nat.zero_le j).trans_lt hj
        exact (div_lt_one hn).mpr (by exact_mod_cast hj)
      rw [hs,hw]
      exact probability (hp.pair ht hb) (hq.pair ht hb) hm hx hz hu hv huv hj'
        (hc.blend _ _) (hd.blend _ _)
    | above ha hf =>
      simp only [Next,Point.D,point,ha,hf]
      constructor <;> apply le_of_eq <;> ring
  simpa only [Next,Point.D,point,Horizontal,mul_assoc] using hh

/-- A positive column on a non-forced row uses the charge and debit
bounds on a covering strip, with a knot or an interpolated control. -/
def Down (a : Test) (D : Bool) (A F : Table) (i j : ℕ) :=
  ∃ (s B t t' v : ℝ) (p : Column) (c : Fee),
    Cell a D A F i j s B t t' v p c ∧ Checked s B (a.u j) p c

theorem Down.vertical (h : Down a D A F i j) : Vertical a D A F i j := by
  obtain ⟨_,_,_,_,_,_,_,hp,hc⟩ := h
  exact hp.vertical hc.check

def accumulated (a : Test) (D : Bool) (k : ℕ) :=
  ∑ i ∈ Finset.range k, a.charge D i a.n

private def complete (a : Test) (D : Bool) (A : Table) (k i j : ℕ) :=
  if i < k then A k a.n + accumulated a D k - accumulated a D i else A i j

private theorem complete_eq (a : Test) (D : Bool) (A : Table) (hi : i ≤ k) :
    complete a D A k i a.n = A k a.n + accumulated a D k - accumulated a D i := by
  rcases hi.eq_or_lt with rfl|h
  · simp [complete]
  · simp [complete,h]

/-- Supply a table defined after the compulsory prefix k, with the
zero terminal row. The total cost of the prefix can be bounded once
in the initial check. No table entries before k need to be provided. -/
theorem of_controls (ha : a.valid) (hk : k ≤ a.m)
    (forced : ∀ i < k, ∀ j, a.permit D i j → j = a.n)
    (terminal : ∀ j ≤ a.n, A a.m j = 0 ∧ F a.m j = 0)
    (zero : ∀ i ∈ Finset.Icc k a.m, A i 0 = 0 ∧ F i 0 = 0)
    (down : ∀ i ∈ Finset.Ico k a.m, ∀ j, 0 < j → a.permit D i j → Down a D A F i j)
    (across : ∀ i ∈ Finset.Ico k a.m, ∀ j < a.n, Across a A F i j)
    (initial : (A k a.n + accumulated a D k) / a.m ≤ bound) : a.dp D bound := by
  have h : Grid.Valid a := ⟨ha⟩
  apply dp (A := complete a D A k) (F := F) ha
  · intro j hj
    simpa [complete,not_lt.mpr hk] using terminal j hj
  · intro i hi j hp
    by_cases hlt : i < k
    · obtain rfl := forced i hlt j hp
      have he : accumulated a D (i+1) = accumulated a D i + a.charge D i a.n :=
        Finset.sum_range_succ _ _
      unfold Vertical
      rw [complete_eq a D A hlt,complete_eq a D A hlt.le,he,h.u_end]
      constructor <;> apply le_of_eq <;> ring
    · have hki := le_of_not_gt hlt
      have hki' := hki.trans (Nat.le_succ i)
      have hh : Vertical a D A F i j := by
        rcases Nat.eq_zero_or_pos j with rfl|hj
        · have hz := zero i (Finset.mem_Icc.mpr ⟨hki,hi.le⟩)
          have hz' := zero (i+1) (Finset.mem_Icc.mpr ⟨hki',hi⟩)
          simp [Vertical,Test.charge,Test.debit,hz.1,hz.2,hz'.1,hz'.2]
        · exact (down i (Finset.mem_Ico.mpr ⟨hki,hi⟩) j hj hp).vertical
      simpa only [Vertical,complete,ite_eq_right hlt,ite_eq_right (not_lt.mpr hki')] using hh
  · rintro i hi j hj ⟨n,hn,hp⟩
    have hki : k ≤ i := le_of_not_gt fun hlt =>
      hj.not_ge ((forced i hlt n hp) ▸ hn)
    simpa only [Horizontal,complete,ite_eq_right (not_lt.mpr hki)] using
      (across i (Finset.mem_Ico.mpr ⟨hki,hi⟩) j hj).horizontal hj
  · rw [complete_eq a D A (Nat.zero_le k),show accumulated a D 0 = 0 by simp [accumulated],
      sub_zero]
    exact initial

end Sharp.Windows.StripDP
