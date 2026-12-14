module

public import ProphetSecretary.WindowGrid
import Mathlib.Tactic.NormNum

/-! Selection of the finite window tests. A probability split uses two
closed subintervals. A profile split compares the true ordinate against
a fixed threshold. The two sides can both be used in the equality case.
The tree checker verifies the bounds and path of every leaf. -/
@[expose] public section
open Real Set
namespace Sharp.Windows.Strip

structure Split where
  node : ℕ
  height : ℕ
  upper : Bool
  deriving DecidableEq

structure Row where
  id : ℕ
  base : Bool
  lo : ℕ
  hi : ℕ
  path : List Split
  deriving DecidableEq

inductive Tree where
  | leaf (r : Row)
  | prob (m : ℕ) (l r : Tree)
  | branch (i h : ℕ) (l r : Tree)

def Row.bonus (r : Row) : Bool := !r.base && decide (250000000 ≤ r.lo)

def Tree.ok (base bonus : Bool) : Tree → ℕ → ℕ → List Split → Bool
  | .leaf r, a, b, path => decide (r.base = base ∧ r.bonus = bonus ∧ r.lo ≤ a ∧
      b ≤ r.hi ∧ r.path = path.reverse)
  | .prob m l r, a, b, path => ok base bonus l a m path && ok base bonus r m b path
  | .branch i h l r, a, b, path =>
      ok base bonus l a b (⟨i,h,true⟩ :: path) && ok base bonus r a b (⟨i,h,false⟩ :: path)

def Tree.rows : Tree → List Row
  | .leaf r => [r]
  | .prob _ l r | .branch _ _ l r => l.rows ++ r.rows

noncomputable section

def val (n : ℕ) : ℝ := n/10^9
def reward (base : Bool) : ℝ := if base then 0.72 else 0.72263539
def coeff (bonus : Bool) : ℝ := if bonus then 0.45 else 0
def Split.fits (F : Fn) (s : Split) : Prop :=
  if s.upper then F (s.node/100) ≤ val s.height else val s.height ≤ F (s.node/100)
def Fits (F : Fn) (p : List Split) := ∀ s ∈ p, s.fits F
def Row.matches (r : Row) (F : Fn) (g q β : ℝ) :=
  reward r.base = g ∧ coeff r.bonus = β ∧ q ∈ Icc (val r.lo) (val r.hi) ∧ Fits F r.path

private theorem val_mono {a b : ℕ} (h : a ≤ b) : val a ≤ val b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

theorem Tree.pick {t : Tree} {base bonus : Bool} {a b : ℕ} {p : List Split}
    {F : Fn} {q : ℝ} (ht : t.ok base bonus a b p = true)
    (hq : q ∈ Icc (val a) (val b)) (hp : Fits F p) :
    ∃ r ∈ t.rows, r.matches F (reward base) q (coeff bonus) := by
  induction t generalizing a b p with
  | leaf r =>
    rw [ok,decide_eq_true_eq] at ht
    refine ⟨r,List.mem_singleton_self _,congrArg reward ht.1,congrArg coeff ht.2.1,
      ⟨(val_mono ht.2.2.1).trans hq.1,hq.2.trans (val_mono ht.2.2.2.1)⟩,?_⟩
    rw [ht.2.2.2.2]
    exact fun s hs => hp s (List.mem_reverse.mp hs)
  | prob m l r ih₁ ih₂ =>
    rw [ok,Bool.and_eq_true] at ht
    rw [rows]
    rcases le_total q (val m) with h|h
    · obtain ⟨x,hx,he⟩ := ih₁ ht.1 ⟨hq.1,h⟩ hp
      exact ⟨x,List.mem_append_left _ hx,he⟩
    · obtain ⟨x,hx,he⟩ := ih₂ ht.2 ⟨h,hq.2⟩ hp
      exact ⟨x,List.mem_append_right _ hx,he⟩
  | branch i h l r ih₁ ih₂ =>
    rw [ok,Bool.and_eq_true] at ht
    rw [rows]
    rcases le_total (F (i/100)) (val h) with h'|h'
    · have hp' : Fits F (⟨i,h,true⟩ :: p) := by
        intro s hs
        rcases List.mem_cons.mp hs with rfl|hs
        · exact h'
        · exact hp s hs
      obtain ⟨x,hx,he⟩ := ih₁ ht.1 hq hp'
      exact ⟨x,List.mem_append_left _ hx,he⟩
    · have hp' : Fits F (⟨i,h,false⟩ :: p) := by
        intro s hs
        rcases List.mem_cons.mp hs with rfl|hs
        · exact h'
        · exact hp s hs
      obtain ⟨x,hx,he⟩ := ih₂ ht.2 hq hp'
      exact ⟨x,List.mem_append_right _ hx,he⟩

def Selects (rows : List Row) := ∀ (F : Fn) (g q β : ℝ), target g q β →
  ∃ r ∈ rows, r.matches F g q β

theorem selection {a b c : Tree} (ha : a.ok true false 0 1000000000 [] = true)
    (hb : b.ok false false 0 250000000 [] = true)
    (hc : c.ok false true 250000000 522050000 [] = true) :
    Selects (a.rows ++ b.rows ++ c.rows) := by
  intro F g q β h
  have hp : Fits F [] := by simp [Fits]
  rcases h with ⟨rfl,hq,rfl⟩|⟨rfl,hq,rfl⟩
  · have hq' : q ∈ Icc (val 0) (val 1000000000) := by
      norm_num [val]
      exact Ioo_subset_Icc_self hq
    obtain ⟨r,hr,he⟩ := Tree.pick ha hq' hp
    exact ⟨r,List.mem_append_left _ (List.mem_append_left _ hr),he⟩
  · split
    next h =>
      have hq' : q ∈ Icc (val 0) (val 250000000) := by
        norm_num [val] at h ⊢
        exact ⟨hq.1.le,h.le⟩
      obtain ⟨r,hr,he⟩ := Tree.pick hb hq' hp
      exact ⟨r,List.mem_append_left _ (List.mem_append_right _ hr),he⟩
    next h =>
      have hq' : q ∈ Icc (val 250000000) (val 522050000) := by
        norm_num [val] at h hq ⊢
        exact ⟨h,hq.2⟩
      obtain ⟨r,hr,he⟩ := Tree.pick hc hq' hp
      exact ⟨r,List.mem_append_right _ hr,he⟩

end
end Sharp.Windows.Strip
